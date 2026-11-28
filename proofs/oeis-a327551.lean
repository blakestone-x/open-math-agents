import OMAStatements.S_oeis_a327551
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cycles of the perfect out-shuffle

The card destinations give doubling modulo the odd integer 2k+1 and one
additional fixed card. Each orbit with additive order d has length equal
to the multiplicative order of 2 modulo d. The cyclotomic factorization
of X^(2k+1)-1 gives the same divisor sum over the two-element field.

Reference: J.-P. Allouche, M. Stipulanti and J.-Y. Yao, "Doubling modulo
odd integers, generalizations, and unexpected occurrences", Remark 3.1,
https://arxiv.org/abs/2504.17564. The orbit-counting argument adapts
the helper lemmas from our formalization of OEIS A220021.
-/

open scoped BigOperators
open MulAction Subgroup

namespace CyclotomicCosets

/-- The literal cosets are the orbits of multiplication by powers of the given unit. -/
noncomputable def cosetCount (q m : ℕ) (hq : q.Coprime m) : ℕ :=
  Nat.card (orbitRel.Quotient (zpowers (ZMod.unitOfCoprime q hq)) (ZMod m))

/-- These group-action orbits are precisely the usual nonnegative-power cyclotomic cosets. -/
theorem mem_coset_iff (q m : ℕ) [NeZero m] (hq : q.Coprime m) (x y : ZMod m) :
    y ∈ orbit (zpowers (ZMod.unitOfCoprime q hq)) x ↔
      ∃ k : ℕ, (q : ZMod m) ^ k * x = y := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨k, _hk, heq⟩ := Finset.mem_image.mp
      (mem_zpowers_iff_mem_range_orderOf.mp g.property)
    refine ⟨k, ?_⟩
    change ((g : (ZMod m)ˣ) : ZMod m) * x = y at hg
    rw [← heq] at hg
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hg
  · rintro ⟨k, hk⟩
    refine ⟨⟨ZMod.unitOfCoprime q hq ^ k, npow_mem_zpowers _ _⟩, ?_⟩
    change ((ZMod.unitOfCoprime q hq ^ k : (ZMod m)ˣ) : ZMod m) * x = y
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hk

theorem orbit_count_weighted {G α : Type*} [Group G] [MulAction G α] [Fintype α] :
    (Nat.card (orbitRel.Quotient G α) : ℚ) =
      ∑ a : α, (Nat.card (orbit G a) : ℚ)⁻¹ := by
  classical
  let Ω := orbitRel.Quotient G α
  let : Fintype Ω := Fintype.ofFinite Ω
  let : ∀ w : Ω, Fintype w.orbit := fun _ => Fintype.ofFinite _
  let e := selfEquivSigmaOrbits' G α
  have hs : (∑ a : α, (Nat.card (orbit G a) : ℚ)⁻¹) =
      ∑ w : Ω, ∑ _a : w.orbit, (Nat.card w.orbit : ℚ)⁻¹ := by
    rw [← Fintype.sum_sigma (fun p : (Σ w : Ω, w.orbit) =>
      (Nat.card p.1.orbit : ℚ)⁻¹)]
    apply Fintype.sum_equiv e
    intro a
    change (Nat.card (orbit G a) : ℚ)⁻¹ =
      (Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' a : Ω)) : ℚ)⁻¹
    rw [orbitRel.Quotient.orbit_mk]
  rw [hs]
  have hc : ∀ w : Ω, (∑ _a : w.orbit, (Nat.card w.orbit : ℚ)⁻¹) = 1 := by
    intro w
    have : Nonempty w.orbit := (orbitRel.Quotient.nonempty_orbit w).to_subtype
    have hn : (Fintype.card w.orbit : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_inv_cancel₀ hn]
  simp_rw [hc]
  simp [Ω, Nat.card_eq_fintype_card]

theorem unit_period (q m : ℕ) (hq : q.Coprime m) (x : ZMod m) :
    Function.minimalPeriod (fun y : ZMod m => ZMod.unitOfCoprime q hq • y) x =
      orderOf (q : ZMod (addOrderOf x)) := by
  rw [orderOf, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  rw [isPeriodicPt_smul_iff, isPeriodicPt_mul_iff_pow_eq_one]
  change (q : ZMod m) ^ k * x = x ↔ (q : ZMod (addOrderOf x)) ^ k = 1
  rw [← Nat.cast_pow]
  calc
    ((q ^ k : ℕ) : ZMod m) * x = x ↔ (q ^ k) • x = (1 : ℕ) • x := by
      simp [nsmul_eq_mul]
    _ ↔ q ^ k ≡ 1 [MOD addOrderOf x] := nsmul_eq_nsmul_iff_modEq
    _ ↔ (q : ZMod (addOrderOf x)) ^ k = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff (q ^ k) 1 (addOrderOf x)).symm

theorem orbit_card (q m : ℕ) [NeZero m] (hq : q.Coprime m) (x : ZMod m) :
    Nat.card (orbit (zpowers (ZMod.unitOfCoprime q hq)) x) =
      orderOf (q : ZMod (addOrderOf x)) := by
  classical
  rw [Nat.card_eq_fintype_card, ← MulAction.minimalPeriod_eq_card, unit_period]

theorem order_dvd_totient (q d : ℕ) [NeZero d] (hq : q.Coprime d) :
    orderOf (q : ZMod d) ∣ d.totient := by
  have h := orderOf_dvd_card (x := ZMod.unitOfCoprime q hq)
  rw [ZMod.card_units_eq_totient] at h
  simpa only [← orderOf_units, ZMod.coe_unitOfCoprime] using h

/-- The standard divisor formula, proved from the literal multiplication orbits. -/
theorem cosetCount_eq_divisor_sum (q m : ℕ) [NeZero m] (hq : q.Coprime m) :
    cosetCount q m hq = ∑ d ∈ m.divisors, d.totient / orderOf (q : ZMod d) := by
  classical
  have hmap : ∀ x ∈ (Finset.univ : Finset (ZMod m)), addOrderOf x ∈ m.divisors := by
    intro x _
    apply Nat.mem_divisors.mpr
    exact ⟨by simpa only [ZMod.card] using (addOrderOf_dvd_card (x := x)), NeZero.ne m⟩
  have hw : (cosetCount q m hq : ℚ) =
      ∑ x : ZMod m, (orderOf (q : ZMod (addOrderOf x)) : ℚ)⁻¹ := by
    simpa only [cosetCount, orbit_card] using
      (orbit_count_weighted (G := zpowers (ZMod.unitOfCoprime q hq)) (α := ZMod m))
  apply Nat.cast_injective (R := ℚ)
  rw [hw, Nat.cast_sum]
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm)).ne'⟩
  have hqd := hq.of_dvd_right hdm
  have hc : (Finset.univ.filter fun x : ZMod m => addOrderOf x = d).card = d.totient := by
    exact IsAddCyclic.card_addOrderOf_eq_totient (by simpa only [ZMod.card] using hdm)
  rw [Nat.cast_div_charZero (order_dvd_totient q d hqd)]
  calc
    (∑ x ∈ Finset.univ.filter (fun x : ZMod m => addOrderOf x = d),
        (orderOf (q : ZMod (addOrderOf x)) : ℚ)⁻¹) =
        ∑ _x ∈ Finset.univ.filter (fun x : ZMod m => addOrderOf x = d),
          (orderOf (q : ZMod d) : ℚ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = (d.totient : ℚ) / (orderOf (q : ZMod d) : ℚ) := by
      simp only [Finset.sum_const, hc, nsmul_eq_mul, div_eq_mul_inv]


end CyclotomicCosets

open Polynomial UniqueFactorizationMonoid
namespace PerfectShuffle

private theorem factors_prod_card {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial (ZMod 2)) (h : ∀ i ∈ s, P i ≠ 0) :
    (normalizedFactors (∏ i ∈ s, P i)).card = ∑ i ∈ s, (normalizedFactors (P i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, normalizedFactors_mul
      (h i (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr
        (fun j hj => h j (Finset.mem_insert_of_mem hj))), Multiset.card_add]
    rw [ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem factor_count (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 2 m) :
    (normalizedFactors ((X : Polynomial (ZMod 2))^m - 1)).toFinset.card =
      ∑ d ∈ m.divisors, d.totient / orderOf (2 : ZMod d) := by
  classical
  have hne : (X : Polynomial (ZMod 2))^m - 1 ≠ 0 :=
    (monic_X_pow_sub_C 1 hm.ne').ne_zero
  have hs : ((X : Polynomial (ZMod 2))^m - 1).Separable := by
    simpa using (separable_X_pow_sub_C' 2 m (1 : ZMod 2)
      (Nat.prime_two.coprime_iff_not_dvd.mp hc) one_ne_zero)
  rw [Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hne).mp hs.squarefree),
    ← prod_cyclotomic_eq_X_pow_sub_one hm, factors_prod_card _ _ (fun d _ => cyclotomic_ne_zero d _)]
  apply Finset.sum_congr rfl
  intro d hd
  have hcd := hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)
  have : NeZero (d : ZMod 2) := ⟨fun H => Nat.prime_two.coprime_iff_not_dvd.mp hcd
    ((CharP.cast_eq_zero_iff (ZMod 2) 2 d).mp H)⟩
  rw [← Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors
    (cyclotomic_ne_zero d (ZMod 2))).mp (squarefree_cyclotomic d (ZMod 2)))]
  have e := normalizedFactors_cyclotomic_card (K := ZMod 2) (p := 2) (f := 1)
    (by simp) hcd
  simpa [← orderOf_units] using e

end PerfectShuffle

open OMA.S_oeis_a327551
namespace PerfectShuffle

def powers (k : ℕ) (x : Residue k) : Set (Residue k) :=
  Set.range (fun t : ℕ => (2 : Residue k)^t * x)

noncomputable def allOrbits (k : ℕ) : Finset (Set (Residue k)) := by
  classical
  exact Finset.univ.image (powers k)

theorem shuffle_some (k : ℕ) (x : Residue k) :
    shuffle k (some x) = some (2*x) := by
  simp only [shuffle, Option.map_some]
  split
  · simp
  · rename_i hx
    have he : 2*(x.val-(k+1))+1+(2*k+1) = 2*x.val := by omega
    have hc := congrArg (fun i : ℕ => (i : Residue k)) he
    rw [Nat.cast_add, ZMod.natCast_self, add_zero] at hc
    simpa only [Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, ZMod.natCast_zmod_val, Option.some.injEq] using hc

theorem iterate_some (k t : ℕ) (x : Residue k) :
    (shuffle k)^[t] (some x) = some ((2 : Residue k)^t*x) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, shuffle_some, pow_succ', mul_assoc]

theorem shuffle_count (k : ℕ) : shuffleCycles k = (allOrbits k).card + 1 := by
  classical
  let orbit (x : Option (Residue k)) := Set.range (fun t : ℕ => (shuffle k)^[t] x)
  have hnone : orbit none = {none} := by
    have H : ∀ t, (shuffle k)^[t] none = none := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
    simp [orbit, H]
  have hsome (x : Residue k) : orbit (some x) = some '' powers k x := by
    simpa only [orbit, powers, iterate_some, Function.comp_def] using
      (Set.range_comp (@some (Residue k)) (fun t : ℕ => (2 : Residue k)^t*x))
  have heq : Finset.univ.image orbit =
      insert {none} ((allOrbits k).image (Set.image (@some (Residue k)))) := by
    ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, allOrbits]
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | none => exact Or.inl hnone
      | some x => exact Or.inr ⟨_, ⟨x, rfl⟩, (hsome x).symm⟩
    · rintro (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨none, hnone⟩
      · exact ⟨some x, hsome x⟩
  have hdisj : ({none} : Set (Option (Residue k))) ∉
      (allOrbits k).image (Set.image (@some (Residue k))) := by
    rintro h
    obtain ⟨s, _, he⟩ := Finset.mem_image.mp h
    have hf : none ∈ some '' s := he.symm ▸ Set.mem_singleton _
    simp at hf
  change (Finset.univ.image orbit).card = _
  rw [heq, Finset.card_insert_of_notMem hdisj,
    Finset.card_image_of_injective _ (Function.Injective.image_injective (fun _ _ h => Option.some.inj h))]

theorem nonzero_count (k : ℕ) : (allOrbits k).card = nonzeroCosets k + 1 := by
  classical
  let s := (Finset.univ : Finset (Residue k)).erase 0
  have hz : powers k 0 = {0} := by simp [powers]
  have hnot : powers k 0 ∉ s.image (powers k) := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have hx0 := (Finset.mem_erase.mp hx).1
    have hm : x ∈ powers k x := ⟨0, by simp⟩
    rw [he, hz] at hm
    exact hx0 hm
  have hdecomp : insert 0 s = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  change (Finset.univ.image (powers k)).card = (s.image (powers k)).card + 1
  rw [← hdecomp, Finset.image_insert, Finset.card_insert_of_notMem hnot]

end PerfectShuffle

open OMA.S_oeis_a327551 MulAction Subgroup
namespace PerfectShuffle

theorem all_eq_cosets (k : ℕ) (hc : Nat.Coprime 2 (2*k+1)) :
    (allOrbits k).card = CyclotomicCosets.cosetCount 2 (2*k+1) hc := by
  classical
  let G := zpowers (ZMod.unitOfCoprime 2 hc)
  let Q := orbitRel.Quotient G (Residue k)
  let : Fintype Q := Fintype.ofFinite Q
  let liftOrbit : Q → Set (Residue k) := orbitRel.Quotient.orbit
  have hp (x : Residue k) : powers k x = liftOrbit (Quotient.mk'' x) := by
    ext y
    exact (CyclotomicCosets.mem_coset_iff 2 (2*k+1) hc x y).symm
  have hi : allOrbits k = Finset.univ.image liftOrbit := by
    ext A
    simp only [allOrbits, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Quotient.mk'' x, (hp x).symm⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn' with
      | h x => exact ⟨x, hp x⟩
  rw [hi, Finset.card_image_of_injective _ orbitRel.Quotient.orbit_injective,
    Finset.card_univ]
  exact (Nat.card_eq_fintype_card (α := Q)).symm

theorem solution : ∀ k : ℕ, shuffleCycles k = nonzeroCosets k + 2 ∧
    shuffleCycles k = factorCount k + 1 := by
  intro k
  have hc : Nat.Coprime 2 (2*k+1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hs := shuffle_count k
  have hn := nonzero_count k
  have hf : factorCount k = (allOrbits k).card := by
    rw [all_eq_cosets k hc, CyclotomicCosets.cosetCount_eq_divisor_sum]
    exact factor_count (2*k+1) (by omega) hc
  omega

end PerfectShuffle

theorem OMA.solution : type_of% @OMA.S_oeis_a327551.main := PerfectShuffle.solution
