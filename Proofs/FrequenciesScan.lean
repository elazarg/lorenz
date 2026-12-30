import Proofs.FrequenciesFold
import Proofs.FrequenciesReplay

/-!
# One scan per query

An invalid query lowers the flag but still pays for every comparison and
writes a private count. Equal event keys take the increment branch.
-/
namespace Lorenz.Library.Frequencies
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def valid (events indexes : List Word) : Bool :=
  indexes.all fun i => decide (i.toNat < events.length)

theorem valid_iff (events indexes : List Word) :
    valid events indexes = true ↔ ∀ i ∈ indexes, i.toNat < events.length := by
  simp [valid,List.all_eq_true]

def frequency (events : List Word) (i : Word) : Word := BitVec.ofNat 32 (events.count i)

def payload (events indexes : List Word) := indexes.map (frequency events)

def rescanFee (events : List Word) (i : Word) :=
  10 + (if i.toNat < events.length then 0 else 2) + 5*events.length + 4*events.count i

private def compareKey : Block :=
  .seq .skip (.branch (.cond (.bin .eq (.var "v") (.var "i")))
    (.seq .skip (.step (.assign "count" (.bin .add (.var "count") (.lit 1))))) .skip)

private def checkKey : Block :=
  let bad := Block.seq .skip (.step (.assign "valid" (.lit 0)))
  let check := Block.branch (.cond (.bin .ge (.var "i") (.var "len(events)"))) bad .skip
  .seq (.seq .skip check) (.step (.assign "count" (.lit 0)))

private def query : Block :=
  .seq (.seq checkKey (.scan (.each 0 "v") compareKey)) (.step (.emit (.var "count")))

private def body : Block :=
  let start := Block.seq .skip (.step (.assign "valid" (.lit 1)))
  .seq (.seq start (.scan (.each 1 "i") query)) (.step (.assign "$result" (.var "valid")))

private theorem checked : scan.provider.body = body := by kernel_rfl

private def Counting (i n ok : Word) (out : List Word) (e : Env) (s : Sink) (k : Word) :=
  e "i" = i ∧ e "len(events)" = n ∧ e "valid" = ok ∧ s.data = out ∧ e "count" = k

private def bump (i k v : Word) : Word := if v = i then k+1 else k
private def fee (i v : Word) := if v = i then 8 else 4

open scoped Fold.Steps in
private theorem compare_step (rs : Readers) (i n ok : Word) (out : List Word) :
    Visit rs "v" compareKey (Counting i n ok out) (bump i) (fee i) := by
  rintro f k v ⟨key,len,yes,data,cnt⟩
  by_cases eq : v = i <;>
    simp [Counting,compareKey,bump,fee,cost,Block.code,guardRunning,Prog.run,Prog.thenRun,
      sem,Test.choose,flag,eq,key,len,yes,data,cnt] <;> rfl

private theorem comparisons (events : List Word) (i k : Word) :
    events.foldl (bump i) k = k + frequency events i ∧
    (events.map (fun v => 1 + fee i v)).sum = 5*events.length + 4*events.count i := by
  induction events generalizing k with
  | nil => simp [frequency]
  | cons v vs ih =>
    rw [List.foldl_cons,(ih _).1,List.map_cons,List.sum_cons,(ih 0).2]
    by_cases eq : v = i <;>
      simp [bump,fee,frequency,eq,BitVec.ofNat_add,BitVec.add_assoc,
        BitVec.add_comm] <;> omega

private def Answering (n : Nat) (e : Env) (s : Sink) (r : Registers) :=
  (e "len(events)").toNat = n ∧ e "valid" = r.1 ∧ s.data = r.2

private def answer (events : List Word) (r : Registers) (i : Word) : Registers :=
  (if i.toNat < events.length then r.1 else 0,frequency events i :: r.2)

open scoped Fold.Steps in
private theorem check (events : List Word) (rs : Readers) (f : Frame) (i ok : Word)
    (out : List Word) (h : Answering events.length f.env f.sink (ok,out)) :
    let s := f.write "i" i
    let t := exec rs checkKey s
    Counting i (f.env "len(events)") (if i.toNat < events.length then ok else 0) out t.env t.sink 0 ∧
    t.cursors = f.cursors ∧
    cost rs checkKey s = .tick (6 + if i.toNat < events.length then 0 else 2) := by
  obtain ⟨size,yes,data⟩ := h
  by_cases lt : i.toNat < events.length
  · have no := Nat.not_le.mpr lt
    simp [checkKey,Counting,cost,Block.code,guardRunning,Prog.run,Prog.thenRun,sem,Test.choose,
      flag,ge_iff_le,BitVec.le_def,size,no,lt,yes,data]
    rfl
  · have bad := Nat.le_of_not_lt lt
    simp [checkKey,Counting,cost,Block.code,guardRunning,Prog.run,Prog.thenRun,sem,Test.choose,
      flag,ge_iff_le,BitVec.le_def,size,bad,lt,data]
    rfl

private theorem query_exec (rs : Readers) (f : Frame) :
    exec rs query f =
      let u := exec rs (.scan (.each 0 "v") compareKey) (exec rs checkKey f)
      {u with sink := u.sink.push (u.env "count")} := by
  have closed : checkKey.exits = false := rfl
  simp [query,exec_seq,exec_step,closed,Block.exits,Act.apply,Expr.eval,Expr.run]

private theorem query_cost (rs : Readers) (f : Frame) :
    cost rs query f =
      ((cost rs checkKey f).seq (cost rs (.scan (.each 0 "v") compareKey)
        (exec rs checkKey f))).seq (.tick 2) := by
  rw [query,cost_seq _ (.seq checkKey (.scan _ _)) _ _ (by rfl),cost_seq _ checkKey _ _ rfl]
  rfl

private theorem query_step (events indexes : List Word) :
    Visit [events,indexes] "i" query (Answering events.length)
      (answer events) (fun i => rescanFee events i - 1) := by
  rintro f ⟨ok,out⟩ i h
  let rs := [events,indexes]
  let s := f.write "i" i
  let t := exec rs checkKey s
  obtain ⟨init,cur,guardFee⟩ := check events rs f i ok out h
  obtain ⟨⟨_,size,yes,data,cnt⟩,tail,paid⟩ :=
    fold_cost (compare_step rs _ _ _ _) rfl 0 t init
  have eq : readAt rs 0 = events := rfl
  rw [eq,(comparisons _ _ _).1] at cnt
  rw [show (0 : Word) + frequency events i = frequency events i by simp] at cnt
  rw [eq,(comparisons _ _ 0).2] at paid
  dsimp only
  rw [query_exec,query_cost]
  refine ⟨?_,tail.trans cur,?_⟩
  · refine ⟨?_,yes,?_⟩
    · exact (congrArg BitVec.toNat size).trans h.1
    · rw [Sink.push_data,data,cnt]
      rfl
  · rw [guardFee,paid,Usage.tick_seq,Usage.tick_seq]
    congr 1
    unfold rescanFee
    omega

private theorem answered (events indexes : List Word) (ok : Word) (out : List Word) :
    indexes.foldl (answer events) (ok,out) =
      (if valid events indexes then ok else 0, (payload events indexes).reverse ++ out) := by
  induction indexes generalizing ok out with
  | nil => simp [valid,payload]
  | cons i is ih =>
    rw [List.foldl_cons,answer,ih]
    by_cases h : i.toNat < events.length <;> simp [valid,payload,h]

private theorem rescan_cost (events indexes : List Word) :
    (indexes.map (fun i => 1 + (rescanFee events i - 1))).sum = (indexes.map (rescanFee events)).sum := by
  have same (i : Word) : 1 + (rescanFee events i - 1) = rescanFee events i := by
    unfold rescanFee
    omega
  simp [same]

theorem rescan (events indexes : List Word) (small : events.length < 2^32) :
    scan.provider.run [events,indexes] [] = (payload events indexes,flag (valid events indexes)) ∧
      (scan.provider.pass [events,indexes] []).2 =
        .tick (5 + (indexes.map (rescanFee events)).sum) := by
  let rs := [events,indexes]
  let f := scan.provider.start rs []
  let s := f.write "valid" 1
  have start : Answering events.length s.env s.sink (1,[]) := by
    simp [s,f,Answering,Frame.env_write,Func.start,layout.scanReaders,layout.scanParams]
    change (BitVec.ofNat 32 events.length).toNat = events.length ∧ ([] : List Word) = []
    simp [Nat.mod_eq_of_lt small]
  obtain ⟨⟨_,yes,out⟩,_,gas⟩ := fold_cost (query_step events indexes) rfl 1 s start
  have data : readAt [events,indexes] 1 = indexes := rfl
  rw [data,answered] at yes out
  rw [data,rescan_cost] at gas
  constructor
  · unfold Func.run Func.pass
    rw [checked]
    let t := exec rs (.scan (.each 1 "i") query) s
    change ((t.write "$result" (t.env "valid")).output.reverse,
      (t.write "$result" (t.env "valid")).env "$result") = _
    simp [Frame.env_write,sink_write,Frame.output,t,rs,out,yes,flag]
  · rw [Func.pass,checked]
    change cost rs body f = _
    rw [body,cost_seq _ (.seq _ (.scan _ _)) _ _ (by rfl),cost_seq _ (.seq .skip (.step _)) _ _ (by rfl)]
    change ((Usage.tick 2).seq (cost rs (.scan (.each 1 "i") query) s)).seq (.tick 2) = _
    rw [gas,Usage.tick_seq,Usage.tick_seq]
    congr 1
    omega

theorem rescan_peak (events indexes : List Word) (small : events.length < 2^32) :
    (scan.provider.pass [events,indexes] []).1.sink.high = indexes.length := by
  rw [Func.peak_eq _ _ _ (by rw [checked]; rfl),(rescan _ _ small).1,payload,List.length_map]

end Lorenz.Library.Frequencies
