import Proofs.AlarmsBytes
import Proofs.AlarmsReserve
import Lorenz.Stream.Append

/-!
# From the alarm stream to a packet

The first word distinguishes an ordered list of positions from a count.
On an undersized request the stream can write a prefix, but its validity
flag prevents any of those words from being published.
-/
namespace Lorenz.Library.Alarms
open Plugin Lorenz.Stream Lorenz.Stream.Fold Scalar

/-- A complete list needs one more word than the number of hits. -/
def packet (xs : List Word) (floor slots : Word) : List Word :=
  if hits xs floor + 1 ≤ limit slots then 0 :: positions xs floor
  else [1, BitVec.ofNat 32 (hits xs floor)]

theorem packet_fits (xs : List Word) (floor slots : Word) (ok : 2 ≤ limit slots) :
    (packet xs floor slots).length ≤ limit slots := by
  unfold packet
  split <;> simp [positions_length] <;> assumption

private def preparePacket : Block :=
  let bound := Block.seq .skip (.step (.assign "limit" capacity))
  let count := Block.seq (.seq bound (.step (.assign "count" (.lit 0)))) countScan
  let tag := Expr.bin .ge (.var "count") (.var "limit")
  let flagged := Block.seq count (.step (.assign "overflow" tag))
  .seq (.seq flagged (.step (.assign "i" (.lit 0)))) reserve

private def store : Block :=
  .branch (.cond (.bin .eq (.var "overflow") (.lit 0))) fill .skip

private def body : Block :=
  let valid := Expr.bin .ge (.var "limit") (.lit 2)
  .seq (.seq preparePacket store) (.step (.assign "$result" valid))

private theorem checked : pipeline.first.provider.body = body := by kernel_rfl

private theorem prepared (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    let f := Frame.start ["samples"] ["floor","slots"] [xs] [floor,slots]
    let t := exec [xs] preparePacket f
    t.env "floor" = floor ∧ (t.env "limit").toNat = limit slots ∧
    t.env "overflow" = flag (decide (limit slots ≤ hits xs floor)) ∧
    t.stopped = false ∧ t.sink.mark = 0 ∧
    t.sink.data.reverse = if hits xs floor < limit slots then
      List.replicate (hits xs floor+1) 0 else [1,BitVec.ofNat 32 (hits xs floor)].take (limit slots) := by
  intro f
  let start := (f.write "limit" (capacity.eval f.env)).write "count" 0
  let c := exec [xs] countScan start
  obtain ⟨a,b,d,fresh,num,alive⟩ := count_exec xs start rfl rfl
  have key : c.env "floor" = floor := a
  have arg : c.env "slots" = slots := b
  have len : (c.env "limit").toNat = limit slots :=
    (congrArg BitVec.toNat d).trans (capacity_eval f.env)
  have cnt : c.env "count" = BitVec.ofNat 32 (hits xs floor) := num
  have fit := Nat.lt_of_le_of_lt (hits_le xs floor) small
  have eq : (c.env "count").toNat = hits xs floor := by
    rw [cnt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  let tag := Bin.ge.eval (c.env "count") (c.env "limit")
  let s := (c.write "overflow" tag).write "i" 0
  have ov : s.env "overflow" = flag (decide (limit (s.env "slots") ≤ (c.env "count").toNat)) := by
    simp [s,tag,Frame.env_write,Bin.eval,BitVec.le_def,len,arg]
  obtain ⟨over,cap,keep,live,mark,out⟩ :=
    reserve_exec [xs] s alive rfl fresh (c.env "count") (by simp [s,Frame.env_write]) ov
  have shape : exec [xs] preparePacket f = exec [xs] reserve s := by
    simp only [preparePacket,exec_seq,exec_step,exec_skip,Block.exits,
      show countScan.exits = false from rfl,Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false]
    rfl
  rw [shape]
  have args : s.env "slots" = slots := by simp [s,Frame.env_write,arg]
  rw [ov,args,eq] at over
  rw [args,eq,cnt] at out
  exact ⟨keep.trans (by simp [s,Frame.env_write,key]),
    (congrArg BitVec.toNat cap).trans (by simp [s,Frame.env_write,len]),over,live,mark,out⟩

private theorem stored (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    let f := Frame.start ["samples"] ["floor","slots"] [xs] [floor,slots]
    let t := exec [xs] store (exec [xs] preparePacket f)
    t.output.reverse = (packet xs floor slots).take (limit slots) ∧
    (t.env "limit").toNat = limit slots := by
  intro f
  let s := exec [xs] preparePacket f
  obtain ⟨key,cap,tag,live,mark,out⟩ := prepared xs floor slots small
  dsimp only [f]
  rw [store,exec_if,packet]
  by_cases enough : hits xs floor < limit slots
  · have room : hits xs floor + 1 ≤ limit slots := enough
    have fits : hits xs floor + 1 < 2^32 :=
      Nat.lt_of_le_of_lt room (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide))
    rw [ite_eq_left enough] at out
    obtain ⟨data,bound⟩ := fill_exec xs s live mark _ fits (by rw [show s.env "floor" = _ from key]) out
    have full : (0#32 :: positions xs floor).length ≤ limit slots := by
      simpa [positions_length] using room
    simp [Expr.eval,Expr.run,Bin.eval,tag,flag,Nat.not_le.mpr enough,room,
      List.take_of_length_le full,-List.reverse_eq_cons_iff]
    exact ⟨data.trans (by simp [show s.env "floor" = _ from key]),(congrArg BitVec.toNat bound).trans cap⟩
  · rw [ite_eq_right enough] at out
    have short : ¬ hits xs floor + 1 ≤ limit slots := enough
    simp [Expr.eval,Expr.run,Bin.eval,tag,flag,Nat.le_of_not_lt enough,short,exec_skip,
      Frame.output,out,cap]

theorem provider_run (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    pipeline.first.provider.run [xs] [floor,slots] =
      ((packet xs floor slots).take (limit slots), flag (decide (2 ≤ limit slots))) := by
  obtain ⟨_,_,_,_,_,_,rd,params⟩ := signature
  obtain ⟨out,cap⟩ := stored xs floor slots small
  unfold Func.run Func.pass Func.start
  rw [checked,rd,params]
  simp only [exec_eq,body,exec_seq,exec_step,Act.apply,Expr.eval,Expr.run,Block.exits,
    show preparePacket.exits = false from rfl,show store.exits = false from rfl,
    Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false,Frame.env_write,ite_true,
    output_write,out]
  simp [Bin.eval,BitVec.le_def,cap]

theorem offer (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    pipeline.offer [xs] [floor,slots] =
      if 2 ≤ limit slots then some (packet xs floor slots) else none := by
  rw [signature.1,Pipeline.offer,Entry.offer,provider_run xs floor slots small]
  by_cases valid : 2 ≤ limit slots
  · simp [flag,valid,List.take_of_length_le (packet_fits xs _ _ valid)]
  · simp [flag,valid]

/-- Even invalid packets count toward storage. There is no rollback, so
the exact peak is the length of the prefix the stream wrote. -/
theorem peak (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    (pipeline.first.provider.pass [xs] [floor,slots]).1.sink.high =
      min (limit slots) (packet xs floor slots).length := by
  have appends : pipeline.first.provider.body.appends = true := by rw [checked]; rfl
  rw [Func.peak_eq _ _ _ appends,provider_run xs floor slots small,List.length_take]

end Lorenz.Library.Alarms
