module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Choose
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A negative answer to Kourovka Notebook problem 16.47

The main declarations are `Conrad.counterexample`, `Conrad.no_iso` and
`Conrad.below_threshold`. The Archimedean condition is for partial orders.
The construction uses a rational ambient space and an additive subgroup
cut out by denominator conditions. No order on the ambient space is used.

Reference for the question: E. I. Khukhro and V. D. Mazurov (eds.),
The Kourovka Notebook, 21st ed., 16.47, p. 106, arXiv:1401.0300v51.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators
namespace Conrad

/-- The Archimedean condition for a partial order, in additive notation. -/
def Arch {A : Type} [AddCommGroup A] [LE A] : Prop :=
  ∀ x y : A, (∀ n : ℕ, 0 < n → n • x ≤ y) → x ≤ 0

/-- Translation invariance and the Archimedean condition for one and the same lattice. -/
def Admits (A : Type) [AddCommGroup A] : Prop :=
  ∃ _ : Lattice A, IsOrderedAddMonoid A ∧ Arch (A := A)

section Order
variable {A : Type} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

lemma disj_add {a b c : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ⊓ c = 0) (k : b ⊓ c = 0) : (a+b) ⊓ c = 0 := by
  let w := (a+b) ⊓ c
  have w0 : 0 ≤ w := le_inf (add_nonneg ha hb) hc
  have wc : w ≤ c := inf_le_right
  have wa : w - a ≤ b := sub_le_iff_le_add.mpr (by rw [add_comm]; exact inf_le_left)
  have pp : (w-a)⁺ ≤ b ⊓ c :=
    le_inf (sup_le wa hb) (sup_le ((sub_le_self w ha).trans wc) hc)
  have e : (w-a)⁺ = 0 := le_antisymm (pp.trans_eq k) (posPart_nonneg _)
  have ww : w ≤ a := sub_nonpos.mp (posPart_eq_zero.mp e)
  exact le_antisymm ((le_inf ww wc).trans_eq h) w0

lemma disj_mul {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ⊓ y = 0) (n : ℕ) :
    (n • x) ⊓ y = 0 := by
  induction n with
  | zero => rw [zero_smul, inf_eq_left.mpr hy]
  | succ n ih => rw [succ_nsmul]; exact disj_add (nsmul_nonneg hx _) hx hy ih h

lemma part_mul (x : A) (n : ℕ) : (n • x)⁺ = n • x⁺ := by
  have h := disj_mul (posPart_nonneg x) (negPart_nonneg x)
    (posPart_inf_negPart_eq_zero x) n
  have e := disj_mul (negPart_nonneg x) (nsmul_nonneg (posPart_nonneg x) n)
    ((inf_comm _ _).trans h) n
  rw [inf_comm, inf_eq_sub_posPart_sub, ← smul_sub, posPart_sub_negPart] at e
  exact (sub_eq_zero.mp e).symm

lemma reflect_mul {x y : A} {n : ℕ} (hn : 0 < n) (h : n • x ≤ n • y) : x ≤ y := by
  by_contra bad
  have p : 0 < (x-y)⁺ := lt_of_le_of_ne (posPart_nonneg _) (by
    intro e
    exact bad (sub_nonpos.mp (posPart_eq_zero.mp e.symm)))
  have u := nsmul_pos p hn.ne'
  rw [← part_mul, smul_sub, posPart_eq_zero.mpr (sub_nonpos.mpr h)] at u
  exact lt_irrefl _ u

lemma partBound {a b c : A} (hc : 0 ≤ c) (h : a ≤ b+c) :
    a⁺ ≤ b⁺+c :=
  sup_le (h.trans (add_le_add_left (le_posPart b) _))
    (add_nonneg (posPart_nonneg _) hc)

lemma rectPos {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x ⊓ y = 0) (a : A) :
    (a + y + x)⁺ - (a + y)⁺ = (a + x)⁺ - a⁺ := by
  have inc (b t : A) (ht : 0 ≤ t) : 0 ≤ (b+t)⁺ - b⁺ ∧ (b+t)⁺ - b⁺ ≤ t := by
    constructor
    · exact sub_nonneg.mpr (sup_le_sup_right (le_add_of_nonneg_right ht) _)
    · exact sub_le_iff_le_add.mpr (by rw [add_comm t]; exact partBound ht le_rfl)
  have h1 := inc (a+y) x hx
  have h2 := inc a x hx
  have h3 := inc (a+x) y hy
  rw [add_right_comm a x y] at h3
  have h4 := inc a y hy
  have eq : (a+y+x)⁺ - (a+y)⁺ - ((a+x)⁺ - a⁺) =
      (a+y+x)⁺ - (a+x)⁺ - ((a+y)⁺ - a⁺) := by abel
  apply le_antisymm
  · apply sub_nonpos.mp
    refine le_trans (le_inf ((sub_le_self _ h2.1).trans h1.2) ?_) hd.le
    rw [eq]
    exact (sub_le_self _ h4.1).trans h3.2
  · apply sub_nonpos.mp
    refine le_trans (le_inf ((sub_le_self _ h1.1).trans h2.2) ?_) hd.le
    rw [← neg_sub, eq, neg_sub]
    exact (sub_le_self _ h3.1).trans h4.2

lemma rect {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x ⊓ y = 0) (a : A) (q : ℤ) :
    (a + q • y + x)⁺ - (a + q • y)⁺ = (a + x)⁺ - a⁺ := by
  have h (n : ℕ) := disj_mul hy hx ((inf_comm _ _).trans hd) n
  cases q with
  | ofNat n =>
    change (a + (n : ℤ) • y + x)⁺ - (a + (n : ℤ) • y)⁺ = _
    rw [Nat.cast_smul_eq_nsmul]
    exact rectPos hx (nsmul_nonneg hy _) ((inf_comm _ _).trans (h n)) a
  | negSucc n =>
    have e := rectPos hx (nsmul_nonneg hy _) ((inf_comm _ _).trans (h (n+1)))
      (a + Int.negSucc n • y)
    have k : a + Int.negSucc n • y + (n+1) • y = a := by
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_succ, Nat.cast_smul_eq_nsmul]; abel
    rw [k] at e
    exact e.symm

/-- The graph argument only needs the layers r = 0 and r = 1. -/
lemma graph {X V : Type} [AddCommGroup X] [AddCommGroup V]
    (ha : Arch (A := A))
    (E : A →+ V) (hinj : Function.Injective E)
    (J B : X →+ V) (P S : V →+ X)
    (pj : ∀ t, P (J t) = 0) (pb : ∀ t, P (B t) = t)
    (sj : ∀ t, S (J t) = t) (sb : ∀ t, S (B t) = 0)
    (T : X →+ X) {x y a : A}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x ⊓ y = 0)
    (H : ∀ q r : ℤ, ∃ t : X,
       E ((a + q • y + r • x)⁺) = J t + B (q • T t + r • t)) :
    y = 0 := by
  let h (q : ℤ) := (a + q • y)⁺
  let d := (a + x)⁺ - a⁺
  let w := S (E d)
  let t := P (E d) - w
  have form (q : ℤ) : E (h q) = J (t - q • T w) + B (q • T (t - q • T w)) := by
    obtain ⟨u,hu⟩ := H q 0
    obtain ⟨v,hv⟩ := H q 1
    simp only [zero_smul, add_zero] at hu
    simp only [one_smul] at hv
    have e : E d = J v + B (q • T v + v) - (J u + B (q • T u)) := by
      unfold d
      rw [← rect hx hy hd a q, map_sub, hv, hu]
    have ew : w = v-u := by simp only [w, e, map_sub, map_add, sj, sb, add_zero]
    have et : P (E d) = q • T v + v - q • T u := by
      simp only [e, map_sub, map_add, pj, pb, zero_add]
    have eu : t - q • T w = u := by
      unfold t
      rw [ew, et, map_sub, smul_sub]
      abel
    rw [eu]
    exact hu
  let D (n : ℤ) := h n + h (-n) - (h 0 + h 0)
  have quad (n : ℤ) : D n = n • n • D 1 := by
    apply hinj
    simp only [D, map_sub, map_add, map_zsmul, form, zero_smul, one_smul, sub_zero,
      neg_smul, map_neg, map_zero, add_zero]
    module
  have h0 : h 0 = a⁺ := by simp [h]
  have bd (n : ℕ) : D n ≤ n • y := by
    have hn := nsmul_nonneg hy n
    have hp : h (n : ℤ) ≤ a⁺ + n • y := by
      unfold h
      rw [Nat.cast_smul_eq_nsmul]
      exact partBound hn le_rfl
    have hm : h (-(n : ℤ)) ≤ a⁺ := by
      unfold h
      rw [neg_smul, Nat.cast_smul_eq_nsmul]
      exact sup_le_sup_right (add_le_of_nonpos_right (neg_nonpos.mpr hn)) _
    unfold D
    rw [h0, sub_le_iff_le_add, ← add_assoc, add_comm (n • y)]
    exact add_le_add hp hm
  have nonpos : D 1 ≤ 0 := by
    apply ha _ y
    intro n hn
    have e := bd n
    rw [quad, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at e
    exact reflect_mul hn e
  apply le_antisymm _ hy
  apply ha _ (a⁺ + a⁺ - a)
  intro n _
  have e : D n ≤ 0 := by
    rw [quad, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact nsmul_nonpos (nsmul_nonpos nonpos _) _
  unfold D at e
  rw [h0, sub_nonpos] at e
  have f : a + n • y ≤ h n := by
    unfold h
    rw [Nat.cast_smul_eq_nsmul]
    exact le_posPart _
  rw [le_sub_iff_add_le, add_comm]
  exact f.trans ((le_add_of_nonneg_right (posPart_nonneg _)).trans e)

end Order

open Cardinal
open scoped Classical

abbrev I := (Order.succ (𝔠 : Cardinal.{0})).ord.ToType
abbrev X := I →₀ ℚ
abbrev Tag := Finset (Set ℕ) × Finset (Set ℕ) × Set ℕ

lemma cardI : #I = Order.succ 𝔠 := Cardinal.mk_ord_toType _
lemma cardTag : #Tag = 𝔠 := by
  simp [Tag, mk_prod, mk_finset_of_infinite]

def code : I ↪ Set (Set ℕ) := Classical.choice <| (Cardinal.le_def _ _).mp (by
  rw [cardI, mk_set, mk_set_nat]
  exact Order.succ_le_of_lt (Cardinal.cantor _))

def bits : Tag ↪ Set ℕ := Classical.choice <| (Cardinal.le_def _ _).mp (by
  rw [cardTag, mk_set_nat])

/-- Rational vectors supported on the initial segment ending at i. -/
def Below (i : I) := {x : X // ∀ j, x j ≠ 0 → j ≤ i}

lemma small (i : I) : #(Below i) ≤ 𝔠 := by
  have hi : #(Set.Iic i) ≤ 𝔠 := by
    apply Order.lt_succ_iff.mp
    refine lt_of_lt_of_eq ?_ cardI
    exact mk_Iic_lt _ (by exact (congrArg Cardinal.ord cardI).trans (Ordinal.type_toType _).symm)
      (by rw [cardI]; exact aleph0_le_continuum.trans (Order.lt_succ _).le)
  let f : Below i → (Set.Iic i →₀ ℚ) := fun x =>
    Finsupp.subtypeDomain (fun j => j ≤ i) x.val
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext j
    by_cases hj : j ≤ i
    · exact DFunLike.congr_fun h (⟨j,hj⟩ : Set.Iic i)
    · rw [not_ne_iff.mp (mt (x.property j) hj), not_ne_iff.mp (mt (y.property j) hj)]
  have : Nonempty (Set.Iic i) := ⟨⟨i, Set.mem_Iic.mpr le_rfl⟩⟩
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_finsupp_of_infinite']
  exact max_le hi (mk_le_aleph0.trans aleph0_le_continuum)

def lab (i : I) : Below i ↪ Set ℕ :=
  Classical.choice <| (Cardinal.le_def _ _).mp (by rw [mk_set_nat]; exact small i)
instance (i : I) : Nonempty (Below i) := ⟨⟨0, by simp⟩⟩

def col (η : Tag) (i : I) : X :=
  if η.1.filter (· ∈ code i) = η.2.1 then
    (Function.invFun (lab i) η.2.2).val else 0

def op (η : Tag) : X →ₗ[ℚ] X := Finsupp.lift X ℚ I (col η)

lemma isolate (s : Finset I) (i : I) :
    ∃ F : Finset (Set ℕ), ∀ j ∈ s, j ≠ i →
       F.filter (· ∈ code j) ≠ F.filter (· ∈ code i) := by
  have h (j : I) : ∃ a : Set ℕ, j ≠ i → ¬ (a ∈ code j ↔ a ∈ code i) := by
    by_cases e : j = i
    · exact ⟨∅, fun ne => (ne e).elim⟩
    by_contra! bad
    exact e (code.injective (Set.ext fun a => (bad a).2))
  choose f hf using h
  refine ⟨s.image f, ?_⟩
  intro j hj ne he
  apply hf j ne
  have e := Finset.mem_image_of_mem f hj
  have g := congrArg (fun u : Finset (Set ℕ) => f j ∈ u) he
  simpa only [Finset.mem_filter, e, true_and, eq_iff_iff] using g

lemma hit {x y : X} (i : I) (hi : x i ≠ 0) (hy : ∀ j, y j ≠ 0 → j ≤ i) :
    ∃ η, op η x = y := by
  obtain ⟨F,hF⟩ := isolate x.support i
  let v : Below i := ⟨(x i)⁻¹ • y, by
    intro j hj
    apply hy j
    intro h
    exact hj (by rw [smul_apply, h, smul_zero])⟩
  let η : Tag := (F, F.filter (· ∈ code i), lab i v)
  refine ⟨η, ?_⟩
  rw [op, Finsupp.lift_apply, Finsupp.sum_eq_single i]
  · have hc : col η i = v.val := by
      simp [col, η, Function.leftInverse_invFun (lab i).injective v]
    rw [hc]
    exact smul_inv_smul₀ hi y
  · intro j hj ne
    have hz := hF j (Finsupp.mem_support_iff.mpr hj) ne
    have hc : col η j = 0 := ite_eq_right hz
    rw [hc, smul_zero]
  · intro; exact zero_smul _ _

/-- In one orientation an operator takes the first nonzero vector exactly to the other. -/
lemma covers {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ η, op η x = y) ∨ (∃ η, op η y = x) := by
  have u := Finsupp.support_nonempty_iff.mpr hx
  have v := Finsupp.support_nonempty_iff.mpr hy
  rcases le_total (y.support.max' v) (x.support.max' u) with h|h
  · exact .inl (hit _ (Finsupp.mem_support_iff.mp (x.support.max'_mem u))
      fun j hj => (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hj)).trans h)
  · exact .inr (hit _ (Finsupp.mem_support_iff.mp (y.support.max'_mem v))
      fun j hj => (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hj)).trans h)

/-- An integral denominator prime to p suffices. -/
def Good (p : ℕ) (x : ℚ) : Prop :=
  ∃ m : ℕ, p.Coprime m ∧ ∃ k : ℤ, x * m = k

lemma goodInt (p : ℕ) (k : ℤ) : Good p (k : ℚ) :=
  ⟨1, Nat.coprime_one_right _, k, by simp⟩

lemma goodZero (p : ℕ) : Good p 0 := by simpa using goodInt p 0

lemma goodAdd {p : ℕ} {x y : ℚ} (hx : Good p x) (hy : Good p y) : Good p (x+y) := by
  obtain ⟨m,hm,a,ea⟩ := hx
  obtain ⟨n,hn,b,eb⟩ := hy
  refine ⟨m*n, hm.mul_right hn, a*n + b*m, ?_⟩
  push_cast
  rw [← ea, ← eb]
  ring

lemma goodNeg {p : ℕ} {x : ℚ} (hx : Good p x) : Good p (-x) := by
  obtain ⟨m,hm,a,ea⟩ := hx
  exact ⟨m,hm,-a, by rw [neg_mul, ea, Int.cast_neg]⟩

lemma goodDiv {p d : ℕ} {x : ℚ} (hx : Good p x)
    (hd : p.Coprime d) (hd0 : d ≠ 0) : Good p ((d : ℚ)⁻¹ * x) := by
  obtain ⟨m,hm,a,ea⟩ := hx
  refine ⟨d*m, hd.mul_right hm, a, ?_⟩
  rw [Nat.cast_mul, mul_mul_mul_comm, inv_mul_cancel₀ (by exact_mod_cast hd0), one_mul, ea]

lemma goodSep {p : ℕ} (hp : Nat.Prime p) (x : ℚ)
    (h : ∀ n : ℕ, ∃ y : ℚ, Good p y ∧ x = (↑(p^n : ℕ) : ℚ) * y) : x = 0 := by
  by_contra hx
  let n := x.num.natAbs
  obtain ⟨y, ⟨m,hm,k,ek⟩, ey⟩ := h n
  have e : (x.num : ℚ) * m = (↑(p^n : ℕ) : ℚ) * (k * (x.den : ℚ)) := by
    rw [← Rat.mul_den_eq_num x, ← ek]
    calc
      _ = ((↑(p^n : ℕ) : ℚ) * y) * (x.den : ℚ) * m := by rw [← ey]
      _ = _ := by ring
  have e' : x.num * (m : ℤ) = ((p^n : ℕ) : ℤ) * (k * x.den) := by exact_mod_cast e
  have dv : p^n ∣ n*m := by
    have t := Int.natAbs_dvd_natAbs.mpr (show ((p^n : ℕ) : ℤ) ∣ x.num * (m : ℤ) from ⟨_,e'⟩)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using t
  have dvd : p^n ∣ n := (hm.pow_left n).dvd_of_dvd_mul_right dv
  have hn : 0 < n := Int.natAbs_pos.mpr (fun z => hx (Rat.zero_of_num_zero z))
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le n)).not_ge
    (Nat.le_of_dvd hn dvd)

abbrev Key := (ℤ × ℤ) ⊕ (ℕ × Bool)

def primes : Key ↪ {p : ℕ // Nat.Prime p} := by
  have h : Set.Infinite {p : ℕ | Nat.Prime p} := fun fin =>
    Nat.not_bddAbove_setOfPred_prime fin.bddAbove
  have : Infinite {p : ℕ // Nat.Prime p} := h.to_subtype
  let f := Classical.choose (Countable.exists_injective_nat Key)
  exact (⟨f, Classical.choose_spec (Countable.exists_injective_nat Key)⟩ :
    Key ↪ ℕ).trans (Infinite.natEmbedding _)

lemma copKey {k l : Key} (h : k ≠ l) : (primes k).val.Coprime (primes l).val := by
  apply (primes k).property.coprime_iff_not_dvd.mpr
  intro d
  rcases (Nat.dvd_prime (primes l).property).mp d with e|e
  · exact (primes k).property.ne_one e
  · exact h (primes.injective (Subtype.ext e))

abbrev Y := Tag →₀ X
abbrev V := X × Y

def combine (q r : ℤ) : Y →ₗ[ℚ] X :=
  Finsupp.lsum ℚ (fun η => q • op η + r • (LinearMap.id : X →ₗ[ℚ] X))

lemma combine_single (q r : ℤ) (η : Tag) (x : X) :
    combine q r (Finsupp.single η x) = q • op η x + r • x := by
  rw [combine, Finsupp.lsum_single]
  rfl

/-- A slope test checks the graph equation. A bit test checks the coordinates
    whose labels have the specified bit at the specified position. -/
def res (k : Key) (η : Tag) (v : V) : X :=
  match k with
  | .inl (q,r) => v.1 - combine q r v.2
  | .inr (n,b) => if decide (n ∈ bits η) = b then v.2 η else 0

lemma resAdd (k : Key) (η : Tag) (u v : V) :
    res k η (u+v) = res k η u + res k η v := by
  rcases k with ⟨q,r⟩|⟨n,b⟩
  · simp only [res, Prod.fst_add, Prod.snd_add, map_add]
    abel
  · simp only [res, Prod.snd_add, add_apply]
    split <;> simp

lemma resMul (k : Key) (η : Tag) (a : ℚ) (v : V) :
    res k η (a • v) = a • res k η v := by
  rcases k with ⟨q,r⟩|⟨n,b⟩
  · simp [res, smul_sub]
  · simp only [res, Prod.smul_snd, smul_apply]
    split <;> simp

lemma resZero (k : Key) (η : Tag) : res k η 0 = 0 := by
  simpa using resMul k η 0 0

/-- The actual group. Each of countably many systems of rational coordinates
    must have denominators prime to its own assigned prime. -/
def group : AddSubgroup V where
  carrier := {v | ∀ k η i, Good (primes k).val (res k η v i)}
  zero_mem' := by
    intro k η i
    rw [resZero]
    exact goodZero _
  add_mem' := by
    intro u v hu hv k η i
    rw [resAdd, add_apply]
    exact goodAdd (hu k η i) (hv k η i)
  neg_mem' := by
    intro v hv k η i
    have e : res k η (-v) = -res k η v := by
      apply eq_neg_of_add_eq_zero_left
      rw [← resAdd, neg_add_cancel, resZero]
    rw [e, neg_apply]
    exact goodNeg (hv k η i)

abbrev G := ↥group

lemma torsion : IsAddTorsionFree G :=
  Function.Injective.isAddTorsionFree group.subtype Subtype.val_injective

def Vanish (k : Key) (v : V) : Prop := ∀ η, res k η v = 0

/-- On the kernel of a test the group allows division by every power of its prime. -/
lemma divide {k : Key} (x : G) (h : Vanish k x.val) (n : ℕ) :
    ∃ y : G, x = ((primes k).val ^ n) • y := by
  let d := (primes k).val ^ n
  have hd : d ≠ 0 := pow_ne_zero _ (primes k).property.ne_zero
  have mem : (d : ℚ)⁻¹ • x.val ∈ group := by
    intro l η i
    rw [resMul, smul_apply, smul_eq_mul]
    by_cases e : l = k
    · subst l
      rw [h, zero_apply, mul_zero]
      exact goodZero _
    · exact goodDiv (x.property l η i) ((copKey e).pow_right _) hd
  refine ⟨⟨_,mem⟩, Subtype.ext ?_⟩
  change x.val = d • ((d : ℚ)⁻¹ • x.val)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hd : (d:ℚ) ≠ 0)]

/-- Infinite divisibility by the assigned prime forces the test to vanish. -/
lemma recover {k : Key} (x : G)
    (h : ∀ n : ℕ, ∃ y : G, x = ((primes k).val ^ n) • y) : Vanish k x.val := by
  intro η
  ext i
  apply goodSep (primes k).property
  intro n
  obtain ⟨y, e⟩ := h n
  refine ⟨res k η y.val i, y.property k η i, ?_⟩
  rw [e, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, resMul, smul_apply, smul_eq_mul]

section Candidate
variable {A : Type} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
variable (f : A ≃+ G)
def coord (f : A ≃+ G) : A →+ V := group.subtype.comp f.toAddMonoidHom

omit [Lattice A] [IsOrderedAddMonoid A] in
lemma coord_inj : Function.Injective (coord f) :=
  Subtype.val_injective.comp f.injective

lemma closed {k : Key} (x : A)
    (h : Vanish k (coord f x)) : Vanish k (coord f (x⁺)) := by
  apply recover (f (x⁺))
  intro n
  obtain ⟨y,e⟩ := divide (f x) h n
  have eq : x = ((primes k).val ^ n) • f.symm y := by
    apply f.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, e]
  refine ⟨f ((f.symm y)⁺), ?_⟩
  rw [eq, part_mul, map_nsmul]

lemma bit_closed (x : A) (n : ℕ) (b : Bool)
    (h : ∀ δ, decide (n ∈ bits δ) = b → (coord f x).2 δ = 0) :
    ∀ δ, decide (n ∈ bits δ) = b → (coord f (x⁺)).2 δ = 0 := by
  have hv : Vanish (.inr (n,b)) (coord f x) := by
    intro δ
    simp only [res]
    split
    · exact h δ ‹_›
    · rfl
  intro δ e
  simpa only [res, e, ↓reduceIte] using closed f x hv δ

lemma base_closed (x : A) (h : (coord f x).2 = 0) : (coord f (x⁺)).2 = 0 := by
  ext δ : 1
  exact bit_closed f x 0 (decide (0 ∈ bits δ)) (by simp [h]) δ rfl

/-- Every label other than η is eliminated by a bit on which the two differ. -/
lemma single_closed (x : A) (η : Tag) (u : X)
    (h : (coord f x).2 = Finsupp.single η u) :
    ∃ t, (coord f (x⁺)).2 = Finsupp.single η t := by
  refine ⟨(coord f (x⁺)).2 η, ?_⟩
  ext δ : 1
  by_cases ne : δ = η
  · subst δ; simp
  have sep : ∃ n, decide (n ∈ bits δ) ≠ decide (n ∈ bits η) := by
    by_contra! bad
    apply ne
    apply bits.injective
    ext n
    simpa using bad n
  obtain ⟨n,e⟩ := sep
  rw [Finsupp.single_eq_of_ne ne]
  refine bit_closed f x n (decide (n ∈ bits δ)) ?_ δ rfl
  intro j hj
  rw [h, Finsupp.single_eq_of_ne]
  exact fun he => e (he ▸ hj.symm)

lemma forced (x : A) (η : Tag) (q r : ℤ) (u : X)
    (h : coord f x = (q • op η u + r • u, Finsupp.single η u)) :
    ∃ t, coord f (x⁺) = (q • op η t + r • t, Finsupp.single η t) := by
  have hv : Vanish (.inl (q,r)) (coord f x) := by
    intro δ
    simp only [res, h, combine_single, sub_self]
  obtain ⟨t, ht⟩ := single_closed f x η u (by rw [h])
  have hh := closed f x hv η
  simp only [res, ht, combine_single] at hh
  exact ⟨t, Prod.ext (sub_eq_zero.mp hh) ht⟩
end Candidate

def Integral (x : X) : Prop := ∀ i, ∃ z : ℤ, x i = z

lemma clearOne (x : X) : ∃ n : ℕ, 0 < n ∧ Integral (n • x) := by
  let d (i : I) := (x i).den
  refine ⟨∏ i ∈ x.support, d i, Finset.prod_pos (fun i _ => (x i).den_pos), ?_⟩
  intro i
  rw [smul_apply, nsmul_eq_mul]
  by_cases h : i ∈ x.support
  · obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d h
    refine ⟨(m : ℤ) * (x i).num, ?_⟩
    rw [hm, Nat.cast_mul, mul_comm (↑(d i) : ℚ), mul_assoc]
    simp only [d, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
  · exact ⟨0, by rw [Finsupp.notMem_support_iff.mp h, mul_zero, Int.cast_zero]⟩

lemma Integral.mul {x : X} (h : Integral x) (m : ℕ) : Integral (m • x) := by
  intro i
  obtain ⟨z,hz⟩ := h i
  exact ⟨m*z, by rw [smul_apply, hz, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩

lemma aux_mem (η : Tag) (x : X) (hx : Integral x) (hy : Integral (op η x)) :
    ((0, Finsupp.single η x) : V) ∈ group := by
  intro k δ i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  rcases k with ⟨q,r⟩|⟨n,c⟩
  · simp only [res, combine_single, zero_sub, neg_apply, add_apply, smul_apply,
      zsmul_eq_mul, ha, hb]
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_mul] using
      goodInt (primes (.inl (q,r))).val (-(q*b+r*a))
  · simp only [res, Finsupp.single_apply]
    split
    · split
      · rw [ha]; exact goodInt _ _
      · exact goodZero _
    · exact goodZero _

def J (η : Tag) : X →+ V :=
  (AddMonoidHom.inr X Y).comp (Finsupp.lsingle (R := ℚ) η).toAddMonoidHom
def B : X →+ V := AddMonoidHom.inl X Y
def P : V →+ X := AddMonoidHom.fst X Y
def S (η : Tag) : V →+ X :=
  (FunLike.evalLinearMap ℚ Y η).toAddMonoidHom.comp (AddMonoidHom.snd X Y)

section Block
variable {A : Type} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
variable (f : A ≃+ G)

/-- Clear denominators of just the chosen two vectors to construct the auxiliary element. -/
lemma noPair (ha : Arch (A := A)) (η : Tag) {x y : A}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x ⊓ y = 0)
    (bx : (coord f x).2 = 0) (by' : (coord f y).2 = 0)
    (hop : op η (coord f x).1 = (coord f y).1) : y = 0 := by
  let u := (coord f x).1
  obtain ⟨m,hm,hi⟩ := clearOne u
  obtain ⟨n,hn,hj⟩ := clearOne (op η u)
  let d := n*m
  have hd0 : 0 < d := Nat.mul_pos hn hm
  have ic : Integral (d • u) := by rw [show d = n*m from rfl, mul_smul]; exact hi.mul n
  have jc : Integral (op η (d • u)) := by
    rw [map_nsmul, show d = m*n from Nat.mul_comm n m, mul_smul]
    exact hj.mul m
  let z : G := ⟨(0, Finsupp.single η (d • u)), aux_mem η _ ic jc⟩
  let a := f.symm z
  have ea : coord f a = (0, Finsupp.single η (d • u)) := by
    change (f (f.symm z)).val = _
    rw [AddEquiv.apply_symm_apply]
  have dd : d • x ⊓ d • y = 0 := by
    rw [inf_comm]
    exact disj_mul hy (nsmul_nonneg hx _) ((inf_comm _ _).trans (disj_mul hx hy hd d)) d
  have eq : d • y = 0 := by
    refine graph ha (coord f) (coord_inj f) (J η) B P (S η)
      (fun t => rfl) (fun t => rfl) (fun t => Finsupp.single_eq_same)
      (fun t => rfl) (op η).toAddMonoidHom
      (nsmul_nonneg hx d) (nsmul_nonneg hy d) dd (a := a) ?_
    intro q r
    have ex : coord f x = (u,0) := Prod.ext rfl bx
    have ey : coord f y = (op η u,0) := Prod.ext hop.symm by'
    have e : coord f (a + q • d • y + r • d • x) =
        (q • op η (d • u) + r • d • u, Finsupp.single η (d • u)) := by
      rw [map_add, map_add, ea, map_zsmul, map_zsmul, map_nsmul, map_nsmul, ex, ey, map_nsmul]
      apply Prod.ext <;> simp
    obtain ⟨t,ht⟩ := forced f _ η q r _ e
    refine ⟨t, ht.trans ?_⟩
    change (_, _) = ((0, Finsupp.single η t) : V) + (_, (0 : Y))
    simp
  exact le_antisymm (reflect_mul hd0 (by rw [eq, smul_zero])) hy

def OnBase (f : A ≃+ G) (x : A) : Prop := (coord f x).2 = 0

lemma totalBase (ha : Arch (A := A)) {x : A} (h : OnBase f x) : x ≤ 0 ∨ 0 ≤ x := by
  have hp := base_closed f x h
  have hn := base_closed f (-x) (by rw [map_neg, Prod.snd_neg, show (coord f x).2 = 0 from h, neg_zero])
  by_contra! bad
  have ne (z : A) (hz : ¬ z ≤ 0) (h2 : (coord f (z⁺)).2 = 0) :
      (coord f (z⁺)).1 ≠ 0 := by
    intro h1
    apply hz
    apply posPart_eq_zero.mp
    apply coord_inj f
    rw [map_zero]
    exact Prod.ext h1 h2
  have np := ne _ bad.1 hp
  have nn := ne _ (fun e => bad.2 (neg_nonpos.mp e)) hn
  have d : x⁺ ⊓ (-x)⁺ = 0 := posPart_inf_negPart_eq_zero x
  rcases covers np nn with ⟨η,he⟩|⟨η,he⟩
  · have e := noPair f ha η (posPart_nonneg _) (posPart_nonneg _) d hp hn he
    exact nn (by rw [e, map_zero]; rfl)
  · have e := noPair f ha η (posPart_nonneg _) (posPart_nonneg _)
      ((inf_comm _ _).trans d) hn hp he
    exact np (by rw [e, map_zero]; rfl)
end Block

/-- Each integral basis element is present in the base subgroup. -/
def atom (i : I) : G := by
  refine ⟨(Finsupp.single i 1, 0), ?_⟩
  intro k η j
  rcases k with ⟨q,r⟩|⟨n,b⟩
  · simp only [res, map_zero, sub_zero, Finsupp.single_apply]
    split
    · simpa using goodInt (primes (.inl (q,r))).val 1
    · exact goodZero _
  · simp only [res, zero_apply, ite_self]
    exact goodZero _

lemma atom_inj : Function.Injective atom := by
  intro i j h
  by_contra ne
  have e := congrArg (fun x : G => x.val.1 i) h
  change (Finsupp.single i (1:ℚ)) i = (Finsupp.single j (1:ℚ)) i at e
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne] at e
  exact one_ne_zero e

lemma cardG : #G = Order.succ 𝔠 := by
  have hi := aleph0_le_continuum.trans (Order.lt_succ 𝔠).le
  have ii : Infinite I := Cardinal.infinite_iff.mpr (by rw [cardI]; exact hi)
  have xx : #X = Order.succ 𝔠 := by
    rw [mk_finsupp_of_infinite, cardI, max_eq_left (mk_le_aleph0.trans hi)]
  have yy : #Y = Order.succ 𝔠 := by
    have : Infinite Tag := Cardinal.infinite_iff.mpr (by rw [cardTag]; exact aleph0_le_continuum)
    rw [mk_finsupp_of_infinite, cardTag, xx, max_eq_right (Order.lt_succ _).le]
  apply le_antisymm
  · refine (mk_le_of_injective (Subtype.val_injective : Function.Injective (Subtype.val : G → V))).trans ?_
    simp only [V, mk_prod, lift_id, xx, yy]
    exact (Cardinal.mul_eq_self hi).le
  · exact cardI.ge.trans (mk_le_of_injective atom_inj)

section Cuts
variable {A : Type} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
variable (f : A ≃+ G) (ha : Arch (A := A))
include f ha

lemma compBase {x y : A} (hx : OnBase f x) (hy : OnBase f y) : x ≤ y ∨ y ≤ x := by
  have e : OnBase f (x-y) := by
    unfold OnBase at *
    rw [map_sub, Prod.snd_sub, hx, hy, sub_self]
  simpa only [sub_nonpos, sub_nonneg] using totalBase f ha e

lemma exceed {e x : A} (he : 0 < e) (be : OnBase f e) (bx : OnBase f x) :
    ∃ n : ℕ, x ≤ n • e := by
  by_contra! bad
  have b : e ≤ 0 := by
    apply ha _ x
    intro n _
    have t : OnBase f (n • e) := by
      unfold OnBase at *
      rw [map_nsmul, Prod.smul_snd, be, smul_zero]
    exact (compBase f ha bx t).resolve_left (bad n)
  exact he.not_ge b

def cut (e x : A) : Set (ℕ × ℤ) := {p | p.2 • e ≤ p.1 • x}

lemma cut_mono_rev {e x y : A} (he : 0 < e) (be : OnBase f e) (bx : OnBase f x)
    (by' : OnBase f y) (same : cut e x = cut e y) : y ≤ x := by
  apply sub_nonpos.mp
  apply ha _ e
  intro n _
  have b : OnBase f (n • x) := by
    unfold OnBase at *
    rw [map_nsmul, Prod.smul_snd, bx, smul_zero]
  have bn : OnBase f (-(n • x)) := by
    unfold OnBase at *
    rw [map_neg, Prod.snd_neg, b, neg_zero]
  obtain ⟨l, hl⟩ := exceed f ha he be b
  obtain ⟨k, hk⟩ := exceed f ha he be bn
  have bd : ∃ z : ℤ, ∀ m : ℤ, m • e ≤ n • x → m ≤ z := by
    refine ⟨l, fun m h => (zsmul_le_zsmul_iff_left he).mp ?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact h.trans hl
  have inh : ∃ z : ℤ, z • e ≤ n • x := by
    refine ⟨-(k:ℤ), ?_⟩
    rw [neg_smul, Nat.cast_smul_eq_nsmul]
    simpa only [neg_neg] using neg_le_neg hk
  obtain ⟨m, hm, hm'⟩ := Int.exists_greatest_of_bdd bd inh
  have en : ¬ (m+1) • e ≤ n • y := by
    intro bad
    have mem : (n, m+1) ∈ cut e y := bad
    rw [← same] at mem
    exact (lt_add_one m).not_ge (hm' _ mem)
  by_contra ne
  rw [smul_sub, sub_le_iff_le_add] at ne
  apply en
  have step : (m+1) • e ≤ e + n • x := by
    rw [add_smul, one_smul, add_comm e]
    exact add_le_add_left hm e
  have byy : OnBase f (n • y) := by
    unfold OnBase at *
    rw [map_nsmul, Prod.smul_snd, by', smul_zero]
  have bex : OnBase f (e + n • x) := by
    unfold OnBase at *
    rw [map_add, Prod.snd_add, be, b, add_zero]
  exact step.trans ((compBase f ha byy bex).resolve_left ne)

/-- A candidate Archimedean order on a copy of G gives too many distinct cuts. -/
theorem impossible : False := by
  let v (i : I) := f.symm (atom i)
  have bv (i : I) : OnBase f (v i) := by
    change (f (f.symm (atom i))).val.2 = 0
    rw [AddEquiv.apply_symm_apply]
    rfl
  have vi : Function.Injective v := f.symm.injective.comp atom_inj
  have hi : Infinite I := Cardinal.infinite_iff.mpr (by
    rw [cardI]; exact aleph0_le_continuum.trans (Order.lt_succ _).le)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  have diff (k l : I) : OnBase f (v k - v l) := by
    unfold OnBase
    rw [map_sub, Prod.snd_sub, bv k, bv l, sub_self]
  have pos : ∃ e : A, 0 < e ∧ OnBase f e := by
    rcases compBase f ha (bv i) (bv j) with h|h
    · exact ⟨_, sub_pos.mpr (lt_of_le_of_ne h (vi.ne ne)), diff j i⟩
    · exact ⟨_, sub_pos.mpr (lt_of_le_of_ne h (vi.ne ne.symm)), diff i j⟩
  obtain ⟨e,he,be⟩ := pos
  have hc : Function.Injective (fun k => cut e (v k)) := by
    intro k l eq
    exact vi (le_antisymm (cut_mono_rev f ha he be (bv l) (bv k) eq.symm)
      (cut_mono_rev f ha he be (bv k) (bv l) eq))
  have h := mk_le_of_injective hc
  rw [cardI, mk_set] at h
  exact (Order.lt_succ 𝔠).not_ge (h.trans (Cardinal.power_le_power_left
    (by norm_num : (2 : Cardinal.{0}) ≠ 0) mk_le_aleph0))
end Cuts

/-- Every torsion-free abelian group of cardinality at most continuum embeds
    in the additive reals, by passing to the divisible hull. -/
lemma embedReal (A : Type) [AddCommGroup A] [IsAddTorsionFree A] (h : #A ≤ 𝔠) :
    ∃ f : A →+ ℝ, Function.Injective f := by
  have hu : #(DivisibleHull A) ≤ 𝔠 := by
    let g : A × ℕ+ → DivisibleHull A := fun p => DivisibleHull.mk p.1 p.2
    have sur : Function.Surjective g := by
      intro x
      induction x using DivisibleHull.ind with
      | mk a d => exact ⟨(a,d),rfl⟩
    refine (mk_le_of_surjective sur).trans ?_
    rw [mk_prod, lift_id, lift_id]
    have hpn : #(ℕ+) ≤ 𝔠 := mk_le_aleph0.trans aleph0_le_continuum
    exact (mul_le_mul' h hpn).trans_eq continuum_mul_self
  have hr : Module.rank ℚ ℝ = 𝔠 := by
    refine (Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ ?_).trans mk_real
    rw [lift_id,lift_id,mk_real]
    exact mk_le_aleph0.trans_lt aleph0_lt_continuum
  have rank : Module.rank ℚ (DivisibleHull A) ≤ Module.rank ℚ ℝ :=
    (rank_le_card _ _).trans (hu.trans_eq hr.symm)
  obtain ⟨f,hf⟩ := rank_le_iff_exists_linearMap.mp rank
  have : HasUniqueDiv A := IsAddTorsionFree.hasUniqueDiv
  exact ⟨f.toAddMonoidHom.comp (DivisibleHull.coeAddMonoidHom A),
    hf.comp DivisibleHull.coe_injective⟩

theorem small_admits (A : Type) [AddCommGroup A] [IsAddTorsionFree A] (h : #A ≤ 𝔠) :
    Admits A := by
  obtain ⟨f,hf⟩ := embedReal A h
  let : LinearOrder A := LinearOrder.lift' f hf
  have order : IsOrderedAddMonoid A := by
    refine { add_le_add_left := ?_ }
    intro a b hab c
    change f a ≤ f b at hab
    change f (a + c) ≤ f (b + c)
    rw [map_add, map_add]
    exact add_le_add_left hab _
  refine ⟨inferInstance, order, ?_⟩
  intro x y bound
  change f x ≤ f 0
  rw [map_zero]
  by_contra! bad
  obtain ⟨n,hn⟩ := Archimedean.arch (f y) bad
  have e : f ((n+1) • x) ≤ f y := bound _ (Nat.succ_pos n)
  rw [map_nsmul, succ_nsmul] at e
  exact (lt_add_of_pos_right _ bad).not_ge (e.trans hn)

/-- This is the literal torsion-free condition in the question. -/
def TF (A : Type) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : A, n • x = 0 → x = 0

theorem tf_iff (A : Type) [AddCommGroup A] : TF A ↔ IsAddTorsionFree A := by
  constructor
  · intro h
    constructor
    intro n hn x y _ eq
    exact sub_eq_zero.mp (h n (Nat.pos_of_ne_zero hn) (x-y) (by rw [smul_sub, eq, sub_self]))
  · intro ht n hn x hx
    exact eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all x 0)
      (by rw [hx, smul_zero])

theorem no_iso {A : Type} [AddCommGroup A] (f : A ≃+ G) : ¬ Admits A := by
  rintro ⟨l,mon,ha⟩
  exact impossible f ha

theorem no_order : ¬ Admits G := no_iso (AddEquiv.refl G)

/-- Negative answer to Kourovka Notebook problem 16.47, with sharp cardinality. -/
theorem counterexample :
    ∃ (A : Type) (_ : AddCommGroup A), TF A ∧ #A = Order.succ 𝔠 ∧ ¬ Admits A :=
  ⟨G, inferInstance, (tf_iff G).mpr torsion, cardG, no_order⟩

/-- Every smaller torsion-free abelian group admits such an order. -/
theorem below_threshold (A : Type) [AddCommGroup A] (tf : TF A)
    (h : #A < Order.succ 𝔠) : Admits A := by
  have : IsAddTorsionFree A := (tf_iff A).mp tf
  exact small_admits A (Order.lt_succ_iff.mp h)

end Conrad
end
end

#print axioms Conrad.counterexample
#print axioms Conrad.below_threshold
#print axioms Conrad.no_iso

public section

/-! A second statement of the problem, without the definitions
`Conrad.TF`, `Conrad.Arch` and `Conrad.Admits` in the conclusion.
The translation law only assumes one direction. Its converse follows by
translation by the negative of the same element. -/

namespace Audit
open Cardinal

theorem problem_16_47 :
    ∃ (A : Type) (_ : AddCommGroup A),
      (∀ n : ℕ, 0 < n → ∀ x : A, n • x = 0 → x = 0) ∧
      #A = Order.succ (2 ^ ℵ₀) ∧
      ¬ ∃ _ : Lattice A,
        (∀ a b c : A, a ≤ b → a + c ≤ b + c) ∧
        (∀ x y : A, (∀ n : ℕ, 1 ≤ n → n • x ≤ y) → x ≤ 0) := by
  obtain ⟨A,g,tf,size,hn⟩ := Conrad.counterexample
  refine ⟨A,g,tf,size,?_⟩
  rintro ⟨l,tr,arch⟩
  apply hn
  have mon : IsOrderedAddMonoid A :=
    { add_le_add_left := fun a b h c => tr a b c h }
  exact ⟨l,mon,arch⟩

theorem all_smaller (A : Type) [AddCommGroup A]
    (tf : ∀ n : ℕ, 0 < n → ∀ x : A, n • x = 0 → x = 0)
    (h : #A < Order.succ (2 ^ ℵ₀)) :
    ∃ _ : Lattice A,
      (∀ a b c : A, a ≤ b → a + c ≤ b + c) ∧
      (∀ x y : A, (∀ n : ℕ, 1 ≤ n → n • x ≤ y) → x ≤ 0) := by
  obtain ⟨l, mon, arch⟩ := Conrad.below_threshold A tf h
  exact ⟨l, fun a b c hab => mon.add_le_add_left a b hab c, arch⟩

end Audit
end

#print axioms Audit.problem_16_47
#print axioms Audit.all_smaller
