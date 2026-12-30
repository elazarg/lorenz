import Lorenz.Plugin.Lookup.Machine
import Lorenz.Plugin.Pipeline.Correct

/-!
# Correspondence for an in-place query between passes

The producer proves which words the wrapper may visit. The query pass
preserves the length and all untouched readers. This lets the ordinary
pipeline proof handle the remaining helpers with the reduced call grant.
-/
namespace Lorenz.Plugin.Lookup
open Wasm (Word Env Cost)
open Memory (Words Contains)
open Pipeline (Slots Buffers Route Lowered Watch)
open Lorenz.Stream (Readers)

variable {w : Env} {mem : Words} {steps cells frames calls : Word}
  {rs : Readers} {args xs : List Word} {middle base : Nat}

private theorem header_calls {r : Slots}
    (slots : r.Ready middle w rs args steps cells frames calls) : w 4 = calls := by
  have h := slots.header
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
  exact h.2.2.2.2.1

/-- Updating the cursor and quota leaves the new head, all remaining
external lengths and the consumer's scalar arguments intact. -/
private theorem resume_ready {r : Slots} {n : Word}
    (slots : r.Ready middle (Wasm.store w middle n) rs args steps cells frames calls)
    (head : r.head = middle) (prior : 0 < r.prior) (word : 4 < r.word) (left : Word) :
    r.Ready middle (resumeEnv w middle n left) rs args steps cells frames left := by
  have segment (start count : Nat) (high : 4 < start) :
      (List.range' start count).map (resumeEnv w middle n left) =
        (List.range' start count).map (Wasm.store w middle n) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range'_1.mp hi
    simp only [resumeEnv,Wasm.store,ite_eq_right (by omega : i ≠ 4),ite_eq_right (by omega : i ≠ 0)]
  refine ⟨?_,(segment _ _ (by omega)).trans slots.lengths,(segment _ _ word).trans slots.params,
    slots.grantsBelow,slots.lengthsBelow,slots.paramsBelow⟩
  have h := slots.header
  have := slots.grantsBelow
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
  rw [← h.1,← h.2.1,← h.2.2.1,← h.2.2.2.1]
  simp [resumeEnv,Wasm.store,head,show middle ≠ 4 by omega,show middle ≠ 0 by omega]

private theorem balance_toNat (r : Scan α) (calls : Word) :
    (balance r calls).toNat = r.remaining calls.toNat := by
  rw [balance,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) calls.isLt)

private theorem append_complete (x y : Cost) (r : Receipt) :
    appendCost x (complete y r) = complete (appendCost x y) r := by
  simp [complete,appendCost,Nat.add_assoc]

/-- A failed visit cannot run the consumer. A successful one passes on
the exact remaining quota and the observed payload in the same buffer. -/
private theorem afterVisit_eq (s : Spec) (ports : Ports) (lookup : Host) (host : Delivery.Host)
    (t : Pipeline) (rest : Route) (rs : Readers) (args : List Word) (mask : Watch)
    (steps cells frames : Word) (quota : w 4 = calls)
    (loaded : Contains mem base xs) (fits : base + xs.length ≤ 2^30)
    (suffix : ∀ ys out, (fill s lookup xs calls.toNat).result = .done ys →
      Contains out base ys → (∀ i, i < base → out i = mem i) →
      ∀ left : Word, rest.execute middle (Delivery.primary ports host)
        (resumeEnv w middle (BitVec.ofNat 32 xs.length) left) out mask =
        (some ((send t rs args ys).finish left.toNat (Delivery.primary ports host)),
          rest.tally steps cells frames left (ys :: rs) args)) :
    let r := fill s lookup xs calls.toNat
    let receipt := after ports t rs args calls.toNat host r
    afterVisit ports rest middle w (BitVec.ofNat 32 xs.length)
      (visit s lookup base xs.length calls.toNat mem) host mask =
      (some receipt,complete (handoff r rest steps cells frames calls rs args) receipt) := by
  dsimp only
  have queries := visit_queries s lookup calls.toNat loaded fits
  cases h : (fill s lookup xs calls.toNat).result with
  | stop why =>
    have halt := visit_stop s lookup calls.toNat loaded fits h
    simp only [afterVisit,after,handoff,halt,h,queries,Scan.charge]
    cases why <;> rfl
  | done ys =>
    obtain ⟨out,step,changed,kept⟩ := visit_done s lookup calls.toNat loaded fits h
    have paid : balance (visit s lookup base xs.length calls.toNat mem) calls =
        balance (fill s lookup xs calls.toNat) calls := by
      simp only [balance,Scan.remaining,queries]
    have go := suffix ys out h changed (fun i hi => kept i (.inl hi))
    simp only [afterVisit,step,quota,paid,go,Delivery.continueMeter_ok,
      after,handoff,h,queries,Scan.charge,Option.map_some]
    simp only [balance_toNat,complete,appendCost,Nat.add_assoc]

private theorem execute_eq (s : Spec) (ports : Ports) {e : Entry} {t : Pipeline}
    (d : Lowered (.more e t)) (g : Plan) (lookup : Host) (host : Delivery.Host)
    (mask : Watch) {b : Buffers}
    (sized : (Pipeline.more e t).Sized) (positive : 0 < g.readers)
    (slots : (Slots.start g).Ready g.arity w rs args steps cells frames calls)
    (ready : b.Ready (Slots.start g) (.more e t) g.pages mem rs)
    (size : Within (sizes rs) e.limit (Pipeline.more e t).caps)
    (arity : args.length = (Pipeline.more e t).params)
    (cover : Pipeline.permits (regions s lookup calls (.more e t)
      (d.route g (Slots.start g) b) rs args) mask) :
    let route := d.route g (Slots.start g) b
    let receipt := action s ports (.more e t) rs args calls.toNat lookup host
    execute s ports route g.arity w mem lookup host mask =
      (some receipt,complete (tallyRoute s lookup steps cells frames calls rs args route) receipt) := by
  cases d with
  | more a rest =>
    obtain ⟨init,r,out,ok⟩ := Pipeline.head_pass (c := .more e t) a sized slots ready size arity
    simp only [Pipeline.first,Pipeline.cut,Pipeline.splitAt] at init ok
    simp only [Lowered.route,regions,Pipeline.permits] at cover
    have charge := ok.charged (mask.headD {}) cover.1
    let x := Pipeline.atCall a (Slots.start g) b g.pages
    have rd : x.plan.readers = e.provider.readers.length := a.readers
    have wd : x.params = e.provider.params.length := by
      simp [x,Pipeline.Call.params,Pipeline.atCall,Plan.atSite,a.arity,a.readers]
    dsimp only [x] at rd wd
    simp only [Lowered.route,execute,init,charge,ok.flag,ok.count,header_calls slots,tallyRoute,
      rd,wd,Code.meter_eval,ok.logical,Option.getD_some,ok.status,ok.words,action,Entry.offer]
    let left := rs.take e.provider.readers.length
    let words := args.take e.provider.params.length
    let sent := e.provider.run left words
    by_cases bad : sent.2 = 0
    · dsimp only [sent,left,words] at bad
      simp only [bad,ite_true,Word]
      rfl
    have width : sent.1.length ≤ e.maxWidth := Pipeline.result_width e left words (by
      rw [sizes,List.map_take]; exact Pipeline.prefix_le sized size)
    have room : b.dest + e.maxWidth ≤ g.pages * 16384 := (ready.room a).2
    have fits : b.dest + sent.1.length ≤ 2^30 := by have := ready.pageLimit; omega
    have count : (BitVec.ofNat 32 sent.1.length).toNat = sent.1.length := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    let tail := rest.route g ((Slots.start g).next g.arity a.plan) b.next
    have go := afterVisit_eq (middle := g.arity) s ports lookup host t tail
      (rs.drop e.provider.readers.length) (args.drop e.provider.params.length) mask.tail
      steps cells frames (header_calls slots) ok.stored fits (by
        intro ys changed filled data kept credit
        have len := fill_length filled
        have small := Nat.le_trans (Nat.le_of_eq len) width
        have memory := ready.next g.arity a small data
          (fun i hi => (kept i hi).trans (ok.kept i hi))
        have scope := slots.next a.plan (k := e.provider.params.length)
          (by rw [a.readers]; exact a.arity) (by rw [a.readers]; exact e.positive)
          (by rw [a.readers,ready.count,Pipeline.readers]; omega)
          (by rw [arity,Pipeline.params]; omega) ys
        rw [a.readers] at scope
        have resumed := resume_ready scope rfl (by simp only [Slots.next,Slots.start]; omega)
          (by simp only [Slots.next,Slots.start]; omega) credit
        rw [len] at resumed
        have fit : Within (sizes (ys :: rs.drop e.provider.readers.length)) t.limit t.caps := by
          rw [sizes,List.map_cons,List.map_drop]
          exact Pipeline.next_le sized size small
        have watch := cover.2
        dsimp only [sent,left,words] at bad
        simp only [ite_eq_right bad,consumerRegions,filled] at watch
        exact Pipeline.execute rest g _ mask.tail sized.2 resumed memory fit
          (by simp [arity,Pipeline.params]) watch)
    dsimp only [sent,left,words,tail] at bad count go
    simp only [ite_eq_right bad,bne_iff_ne,ite_eq_left bad,count,go]
    exact Prod.ext rfl (append_complete ..)

/-- The checked wrapper issues exactly the source queries and publication
attempts. A denied gate needs no staging or access permissions. -/
theorem dispatch_eq (s : Spec) (ports : Ports) {e : Entry} {t : Pipeline}
    (a : Pipeline.Prepared (.more e t)) (rs : Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) (lookup : Host)
    (host : Delivery.Host) (mask : Watch)
    (len : span (sizes rs) < 2^32) (count : rs.length = (Pipeline.more e t).readers)
    (arity : args.length = (Pipeline.more e t).params)
    (loaded : (Pipeline.more e t).admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs)
    (cover : (Pipeline.more e t).admitted (sizes rs) args (allowance steps cells frames) = true →
      Pipeline.permits (regions s lookup calls (.more e t) a.image.route rs args) mask) :
    let receipt := run s ports (.more e t) rs args (allowance steps cells frames) calls.toNat lookup host
    dispatch s ports a.image (Memory.start rs args steps cells frames calls mem) lookup host mask =
      (some receipt,complete (tally s lookup a.image rs args steps cells frames calls) receipt) := by
  simp only [dispatch,Memory.start,tally,run,a.gateMeter rs args steps cells frames calls len count arity]
  cases h : (Pipeline.more e t).admitted (sizes rs) args (allowance steps cells frames) with
  | false => rfl
  | true =>
    have size := (((Pipeline.more e t).admitted_iff _ _ _).mp h).1
    have pos := (Pipeline.more e t).readers_pos
    have slots := Slots.ready a.gate a.saves.all rs args steps cells frames calls
      (by rw [count]; exact pos) count.symm
      (by change (Pipeline.more e t).arity = _; rw [arity]; rfl) (Nat.le_add_right _ _)
    have body := execute_eq s ports a.code a.gate lookup host mask a.sized pos slots
      (a.ready count size (loaded h)) size arity (cover h)
    simp only [Pipeline.Prepared.image,Pipeline.Image.middle,body]
    exact Prod.ext rfl (append_complete ..)

end Lorenz.Plugin.Lookup
