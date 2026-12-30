import Lorenz.Plugin.Chain.Pass

/-!
# From the producer's scratch to the consumer's first reader

The guest preserves the remaining external inputs. They lie before
the first store, even if the producer later abandons pending output.
-/
namespace Lorenz.Plugin.Chain.Prepared
open Memory (Staged Contains Words Machine)
open Wasm (Word)
open Lorenz.Stream (readAt Readers)

variable {c : Chain} (a : Prepared c)

theorem routing : Image.Args c a.image :=
  ⟨rfl,rfl,rfl,a.first.readers,a.first.arity,a.last.readers,a.last.arity⟩

theorem staged_front {rs : Readers} {mem : Words} (loaded : Staged a.image.gate mem rs) :
    Staged a.image.first mem (rs.take c.cut) := by
  intro i hi
  rw [a.routing.firstReaders] at hi
  have ok : i < c.readers := Nat.lt_of_lt_of_le hi (Nat.le_add_right ..)
  simpa [image, Plan.base, a.first.limit, readAt, List.getElem?_take_of_lt hi, limit]
    using loaded i ok

theorem staged_back {rs : Readers} {mem after : Words} {xs : List Word}
    (loaded : Staged a.image.gate mem rs) (valid : span (sizes rs) ≤ c.limit)
    (stored : Contains after a.image.first.scratch xs)
    (kept : ∀ i, i < a.image.first.scratch → after i = mem i) :
    Staged a.image.last after (xs :: rs.drop c.cut) := by
  intro r hr
  rw [a.routing.lastReaders] at hr
  cases r with
  | zero =>
    rw [a.middle,← a.front]
    exact stored
  | succ r =>
    have ok : c.cut + r < c.readers := by unfold readers; omega
    have base : a.image.last.base (r+1) = a.image.gate.base (c.cut+r) := by
      simp [image, Plan.base]
    rw [base,show readAt (xs :: rs.drop c.cut) (r+1) = readAt rs (c.cut+r) by
      simp [readAt,List.getElem?_drop]]
    intro j v h
    have hj : j < c.limit :=
      Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).choose
        (Nat.le_trans (Stream.length_readAt rs _ _ (bounded rs)) valid)
    have before := a.image.gate.reader_end (r := c.cut+r) ok trivial
    have endAt : a.image.gate.scratch = c.intermediate := rfl
    rw [endAt,← a.front] at before
    rw [kept _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) before)]
    exact loaded (c.cut+r) ok j v h

variable (rs : Readers) (args : List Word) (steps cells frames calls : Word) (mem : Words)
  (count : rs.length = c.readers) (arity : args.length = c.params)
  (valid : span (sizes rs) ≤ c.limit)
  (loaded : Staged a.image.gate mem rs)

include count arity valid loaded

theorem front_pass :
    ∃ r out, Passed c.first a.image.first (rs.take c.cut) (args.take c.splitAt)
      steps cells frames calls mem r out := by
  have pos : a.image.first.scratch < 2^30 := by
    rw [a.front]
    have := a.address
    unfold output at this
    omega
  have room : a.image.first.scratch + c.first.provider.width c.limit ≤ c.pages * 16384 := by
    rw [a.front]
    have := a.memory.2
    have := c.width_le
    unfold capacity output at *
    omega
  exact pass a.first (.front (c.last.provider.readers.length-1)) c.pages trivial pos
    ⟨a.memory.1,room⟩ _ _ _ _ _ _ _ a.first_lt
    (List.length_take_of_le (count.symm ▸ Nat.le_add_right ..))
    (List.length_take_of_le (arity.symm ▸ Nat.le_add_right ..))
    (by rw [sizes,List.map_take]; exact c.prefix_le valid)
    (a.staged_front loaded)

theorem back_pass {r : State} {out : Machine}
    (left : Passed c.first a.image.first (rs.take c.cut) (args.take c.splitAt)
      steps cells frames calls mem r out) :
    let mid := (c.first.provider.run (rs.take c.cut) (args.take c.splitAt)).1
    ∃ z endState, Passed c.last a.image.last (mid :: rs.drop c.cut)
      (args.drop c.splitAt) steps cells frames calls out.mem z endState := by
  intro mid
  have room : a.image.last.scratch + c.last.provider.width c.last.limit ≤ c.pages * 16384 := by
    rw [a.back]
    exact a.memory.2
  have size : mid.length ≤ c.last.limit := by
    have hi := (c.first.pass_priced (rs.take c.cut) (args.take c.splitAt)).2
    rw [sizes,List.map_take] at hi
    dsimp only [mid,Stream.Func.run,Stream.Frame.output]
    rw [List.length_reverse,Stream.Sink.length_eq]
    exact Nat.le_trans (Nat.le_trans (Stream.Sink.bounded _) hi) (c.middle_le valid)
  exact pass a.last (.back c.cut c.limit) c.pages trivial
    (show a.image.last.scratch < 2^30 by rw [a.back]; exact a.address)
    ⟨a.memory.1,room⟩ _ _ _ _ _ _ _ (Nat.lt_trans a.limit_lt (by decide))
    (by rw [List.length_cons,List.length_drop,count,readers]; have := c.last.positive; omega)
    (by rw [List.length_drop,arity,params,Nat.add_sub_cancel_left])
    (by rw [sizes,List.map_cons,List.map_drop]; exact c.suffix_le valid size)
    (a.staged_back loaded valid left.stored left.kept)

end Lorenz.Plugin.Chain.Prepared
