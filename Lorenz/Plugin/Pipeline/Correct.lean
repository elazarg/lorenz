import Lorenz.Plugin.Pipeline.Pass
import Lorenz.Plugin.Pipeline.Gate

/-!
# Source offers and private call traces

The physical execution receives wrapper locals, ordinary memory and a
host. The source arrays appear only in the specification. At every
handoff we recover the same retained prefix and the next argument slice.
-/
namespace Lorenz.Plugin.Pipeline
open Memory (Words Machine)
open Wasm (Env Word)
open Lorenz.Stream (Readers)

variable {c : Pipeline} {s : Slots} {b : Buffers} {rs : Readers} {args : List Word}
  {steps cells frames calls : Word} {mem : Words} {w : Env}

private theorem head_pass (a : Plugin.Prepared c.first) {mid pages : Nat}
    (stride : c.first.caps = [])
    (slots : s.Ready mid w rs args steps cells frames calls)
    (ready : b.Ready s c pages mem rs) (size : span (sizes rs) ≤ c.limit)
    (arity : args.length = c.params) :
    let x := atCall a s b pages
    let readers := rs.take c.cut
    let words := args.take c.splitAt
    x.enter w mem = Memory.start readers words steps cells frames calls mem ∧
      ∃ r out, Passed c.first x.plan readers words steps cells frames calls mem r out := by
  have count : c.cut ≤ rs.length := by
    rw [ready.count]
    cases c with
    | last => exact Nat.le_refl _
    | more => exact Nat.le_add_right ..
  have params : c.splitAt ≤ args.length := by
    rw [arity]
    cases c with
    | last => exact Nat.le_refl _
    | more => exact Nat.le_add_right ..
  have matchArgs := slots.take a.plan (by rw [a.readers]; exact a.arity)
    (by rw [a.readers]; exact c.first.positive) (by rw [a.readers]; exact count) params
  rw [a.readers] at matchArgs
  refine ⟨?_,pass a (b.place s) pages (ready.address a) (ready.room a)
    _ _ _ _ _ _ _ (List.length_take_of_le count) (List.length_take_of_le params)
    (by rw [sizes,List.map_take]; exact c.prefix_le size) stride (ready.staged a) (ready.separate a)⟩
  simp only [Call.enter,atCall,Memory.start,initial_env,matchArgs]

private theorem result_width (e : Entry) (rs : Readers) (args : List Word)
    (size : span (sizes rs) ≤ e.limit) :
    (e.provider.run rs args).1.length ≤ e.provider.width e.limit := by
  have room := (e.pass_priced rs args).2
  simp only [Stream.Func.run,Stream.Frame.output,List.length_reverse,Stream.Sink.length_eq]
  exact Nat.le_trans (Stream.Sink.bounded _) (Nat.le_trans room
    (e.provider.widthAt_le _ (span_le.mp size)))

private def finish (x : Option (List Word)) (calls : Word) (host : List Word → Bool) : Outcome :=
  ((x.map Publication.offer).getD .invalid).finish calls.toNat host

private theorem last_finish (e : Entry) (rs : Readers) (args : List Word)
    (calls : Word) (host : List Word → Bool) :
    settle (e.provider.run rs args).1 (e.provider.run rs args).2 calls.toNat host =
      finish (e.offer rs args) calls host := by
  by_cases h : (e.provider.run rs args).2 = 0#32 <;>
    simp [settle_eq,finish,Entry.offer,Publication.finish,h]

/-- The physical route follows the source offer on both ordinary memory
and memory restricted to each stage's actual access regions. -/
private theorem execute (d : Lowered c) (g : Plan) (host : List Word → Bool) (mask : Watch)
    (sized : c.Sized) (stride : c.uniform = true)
    (slots : s.Ready g.arity w rs args steps cells frames calls)
    (ready : b.Ready s c g.pages mem rs) (size : span (sizes rs) ≤ c.limit)
    (arity : args.length = c.params)
    (cover : permits (c.regions (d.route g s b) rs args) mask) :
    (d.route g s b).execute g.arity host w mem mask =
      (some (finish (c.offer rs args) calls host),
        (d.route g s b).tally steps cells frames calls rs args) := by
  induction d generalizing s w b mem mask rs args with
  | @last e a =>
    obtain ⟨init,r,out,ok⟩ := head_pass (c := .last e) a
      (by simpa [uniform,first] using stride) slots ready size arity
    have full : rs.take (last e).cut = rs := List.take_of_length_le (Nat.le_of_eq ready.count)
    have all : args.take (last e).splitAt = args := List.take_of_length_le (Nat.le_of_eq arity)
    rw [full,all] at init ok
    simp only [first] at init ok
    have charge := ok.charged (mask.headD {}) cover.1
    simp only [Lowered.route,Route.execute,init,charge,ok.finish,ok.flag,ok.quota,Route.tally,
      Code.meter_eval,ok.logical,Option.getD_some,ok.status,offer,last_finish]
    rfl
  | @more e t a rest ih =>
    simp only [uniform,Bool.and_eq_true,List.isEmpty_iff] at stride
    obtain ⟨init,r,out,ok⟩ := head_pass (c := .more e t) a stride.1 slots ready size arity
    simp only [first,cut,splitAt] at init ok
    have charge := ok.charged (mask.headD {}) cover.1
    have rd : (atCall a s b g.pages).plan.readers = e.provider.readers.length := a.readers
    have wd : (atCall a s b g.pages).params = e.provider.params.length := by
      simp [Call.params,atCall,Plan.atSite,a.arity,a.readers]
    simp only [Lowered.route,Route.execute,init,charge,ok.flag,ok.count,Route.tally,rd,wd,
      Code.meter_eval,ok.logical,Option.getD_some,ok.status,ok.words,offer]
    let left := rs.take e.provider.readers.length
    let xs := args.take e.provider.params.length
    let z := e.provider.run left xs
    by_cases bad : z.2 = 0
    · dsimp only [z,left,xs] at bad
      simp only [bad,ite_true,Entry.offer,Word]
      rfl
    have width : z.1.length ≤ e.provider.width e.limit := result_width e left xs (by
      rw [sizes,List.map_take]; exact (more e t).prefix_le size)
    have remaining := ready.next g.arity a (xs := z.1) (mem' := out.mem) width ok.stored ok.kept
    have scope := slots.next a.plan (k := e.provider.params.length) (by rw [a.readers]; exact a.arity)
      (by rw [a.readers]; exact e.positive) (by rw [a.readers,ready.count,readers]; omega)
      (by rw [arity,params]; omega) z.1
    rw [a.readers] at scope
    have fit : span (sizes (z.1 :: rs.drop e.provider.readers.length)) ≤ t.limit := by
      rw [sizes,List.map_cons,List.map_drop]
      exact next_le sized size width
    have next := ih mask.tail sized.2 stride.2 scope remaining fit (by simp [arity,params]) (by
      dsimp only [z,left,xs] at bad
      simp only [Lowered.route,regions,permits,ite_eq_right bad] at cover
      exact cover.2)
    dsimp only [z,left,xs] at bad next
    simp only [ite_eq_right bad,next,Entry.offer,bne_iff_ne,ite_eq_left bad,Option.bind_some]
    rfl

theorem Prepared.dispatch (a : Prepared c) (rs : Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) (host : List Word → Bool) (mask : Watch)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
    (arity : args.length = c.params)
    (loaded : c.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs)
    (cover : c.admitted (sizes rs) args (allowance steps cells frames) = true →
      permits (c.regions a.image.route rs args) mask) :
    a.image.dispatch (Memory.start rs args steps cells frames calls mem) host mask =
      (some (c.run rs args (allowance steps cells frames) calls.toNat host),
        a.image.tally rs args steps cells frames calls) := by
  simp only [Image.dispatch,Memory.start,Image.tally,run,publication,
    a.gateMeter rs args steps cells frames calls len count arity]
  cases h : c.admitted (sizes rs) args (allowance steps cells frames) with
  | false => rfl
  | true =>
    have size := ((c.admitted_iff _ _ _).mp h).1
    have slots := Slots.ready a.gate a.saves.all rs args steps cells frames calls
      (by rw [count]; exact c.readers_pos) count.symm
      (by change c.arity = _; rw [arity]; rfl) (Nat.le_add_right _ _)
    have body := execute a.code a.gate host mask a.sized a.stride slots
      (a.ready count size (loaded h)) size arity (cover h)
    simp only [Prepared.image,Image.middle,body]
    rfl

end Lorenz.Plugin.Pipeline
