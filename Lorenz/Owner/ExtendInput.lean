import Lorenz.Owner.Transform

/-!
# Loading two owners for an extension

The destination stays with the caller during the scan. Its length and
any spare capacity are scalar parameters. The source supplies the guest
reader. Both owners occupy cells before the procedure begins.
-/
namespace Lorenz.Owner.Extend
open Scalar Static Loan.Measured

def keys (o : Origin) (ks : List String) : List String :=
  o.keys ("$target" :: o.prepend "$room" ks)

def words (o : Origin) (d : Nat) (dstSpare srcSpare : Word) (args : List Word) : List Word :=
  o.words srcSpare (BitVec.ofNat 32 d :: o.prepend dstSpare args)

private theorem payload_arity (o : Origin) (d : Nat) (ds : Word)
    {ks : List String} {args : List Word} (h : ks.length = args.length) :
    ("$target" :: o.prepend "$room" ks).length =
      (BitVec.ofNat 32 d :: o.prepend ds args).length := by
  cases o <;> simp [Origin.prepend,h]

theorem arity (o : Origin) (d : Nat) (ds ss : Word)
    {ks : List String} {args : List Word} (h : ks.length = args.length) :
    (keys o ks).length = (words o d ds ss args).length :=
  o.arity ss (payload_arity o d ds h)

private theorem payload_safe (o : Origin) {ks : List String} (h : ks.all safeName) :
    ("$target" :: o.prepend "$room" ks).all safeName := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide,?_⟩
  cases o with
  | fresh => exact h
  | resume _ => exact Bool.and_eq_true_iff.mpr ⟨by decide,h⟩

theorem safe (o : Origin) {ks : List String} (h : ks.all safeName) :
    (keys o ks).all safeName := by
  have all := payload_safe o h
  cases o with
  | fresh => exact all
  | resume _ => exact Bool.and_eq_true_iff.mpr ⟨by decide,all⟩

def length (limit : Nat) : Quantity := (Quantity.read (.var "$target")).cap limit

def room : Origin → Quantity
  | .fresh => .lit 0
  | .resume bound => (Quantity.read (.var "$room")).cap bound

def initial (ks : List String) (limit : Nat) (o : Origin) : Symbol :=
  .pair (.pair (.atom (room o)) (.retained (length limit) false)) (Owner.initial ks o)

def charge (limit : Nat) (o : Origin) : Charges :=
  let dst := match o with
    | .fresh => Origin.fresh.charge (length limit)
    | .resume _ => Charges.mk .zero ⟨((length limit).add (room o)).add (.lit 1), .lit 0⟩ .zero
  dst.seq (o.charge (size limit))

def prior (o : Origin) (d n ds ss : Nat) : Usage :=
  (o.prior d ds).seq (o.prior n ss)

theorem prior_valid (o : Origin) (d n ds ss : Nat) : (prior o d n ds ss).Valid :=
  (o.valid d ds).seq (o.valid n ss)

theorem charge_eval {o : Origin} {limit d n ds ss : Nat} {v : Env}
    (dst : (length limit).eval v = d) (src : (size limit).eval v = n)
    (dstRoom : (room o).eval v = ds) (srcRoom : o.spare.eval v = ss) :
    (charge limit o).eval v = prior o d n ds ss := by
  simp only [charge.eq_def,Charges.eval_seq,prior,o.charge_eval src srcRoom]
  cases o with
  | fresh => rw [Origin.charge_eval .fresh dst dstRoom]
  | resume _ => simp [Origin.prior,hold,dst,dstRoom]

private theorem unpack {o : Origin} {ds : Word} {ks : List String} {args xs : List Word}
    {v : Env} {μ : Rewrite} (bound : ds.toNat ≤ o.bound)
    (data : (initialWords (o.prepend "$room" ks)).eval xs v μ = wordView (o.prepend ds args)) :
    (room o).eval v = ds.toNat ∧ (initialWords ks).eval xs v μ = wordView args := by
  cases o with
  | fresh => exact ⟨(Nat.eq_zero_of_le_zero bound).symm,data⟩
  | resume n =>
    obtain ⟨seen,rest⟩ := Fact.Tree.pair.inj data
    refine ⟨?_,rest⟩
    rw [room,Quantity.eval_cap,Fact.Tree.atom.inj seen]
    exact Nat.min_eq_left bound

/-- Private scan locals may have changed. Agreement on the safe names
and preservation of the destination prefix recover the full typed input. -/
theorem loaded {o : Origin} {ks : List String} {limit : Nat} {args : List Word}
    (dst xs : List Word) (fuel space depth ds ss : Word)
    (droom : ds.toNat ≤ o.bound) (sroom : ss.toNat ≤ o.bound)
    (unique : Distinct (keys o ks)) (valid : ks.all safeName) (count : ks.length = args.length)
    (dlimit : dst.length ≤ limit) (slimit : xs.length ≤ limit)
    (dfits : dst.length < 2^32) (sfits : xs.length < 2^32)
    {v : Env} (same : ∀ k, safeName k →
      v k = register (keys o ks) xs fuel space depth (words o dst.length ds ss args) k)
    (μ : Rewrite) (saved : μ.prefix dst.length = dst) :
    grant v = ⟨fuel.toNat,space.toNat,depth.toNat⟩ ∧
    v "len(input)" = BitVec.ofNat 32 xs.length ∧
    (length limit).eval v = dst.length ∧ o.spare.eval v = ss.toNat ∧
    (initial ks limit o).eval xs v μ =
      .pair (bufferSize.view (owned dst ds.toNat))
        (.pair (bufferSize.view (owned xs ss.toNat)) (wordView args)) ∧
    (charge limit o).eval v = prior o dst.length xs.length ds.toNat ss.toNat := by
  obtain ⟨money,input,seen,data⟩ := Owner.loaded xs fuel space depth ss sroom unique
    (payload_arity o dst.length ds count)
  have all := (Owner.initial_eq xs same μ _ (payload_safe o valid) o).trans data
  obtain ⟨src,fields⟩ := Fact.Tree.pair.inj all
  obtain ⟨target,other⟩ := Fact.Tree.pair.inj fields
  obtain ⟨dstRoom,publicWords⟩ := unpack droom other
  have dstLen : (length limit).eval v = dst.length := by
    rw [length,Quantity.eval_cap,Fact.Tree.atom.inj target,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt dfits,Nat.min_eq_left dlimit]
  have read := (same "len(input)" (by decide)).trans input
  have spare := (Owner.same_spare o same).trans seen
  refine ⟨?_,read,dstLen,spare,?_,charge_eval dstLen (read_size v slimit sfits read) dstRoom spare⟩
  · rw [← money]
    simp only [grant,same "$fuel" (by decide),same "$space" (by decide),same "$depth" (by decide)]
    rfl
  · have tail : (Owner.initial ks o).eval xs v μ =
        .pair (bufferSize.view (owned xs ss.toNat)) (wordView args) :=
      by rw [Owner.initial,Symbol.eval,Fact.Tree.pair.injEq]; exact ⟨src,publicWords⟩
    rw [initial,Symbol.eval,tail]
    simp [Symbol.eval,dstRoom,dstLen,saved,bufferSize,owned_spare]
    rfl

end Lorenz.Owner.Extend
