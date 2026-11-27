/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open SimpleGraph Finset
/-!
# Probability makes counting (sometimes) easy

## Structure
  - Theorem 1
    - proof
  - Ramsey Numbers: existence and binomial upper bound
  - Theorem 2: diagonal Ramsey lower bound
  - Triangle-free graphs with high chromatic number
  - Theorem 3: graphs with large chromatic number and large girth
  - Theorem 4: sampling argument from a linear bound for induced drawings
-/


section
namespace chapter45

variable {α : Type _} [DecidableEq α] {X : Finset α}
variable {d : ℕ} {h_d : d ≥ 2}

/-- `𝓕` is a collection of `d`-sets of `X`-/
@[nolint defsWithUnderscore]
def two_colorable (𝓕 : Finset (Finset X)) :=
  ∃ c : X → Fin 2, ∀ A : Finset X,
  A ∈ 𝓕 → ∃ x y : A, (c (x : X) = (0 : Fin 2)) ∧ (c y = (1 : Fin 2))



theorem remark_1 {d : ℕ} : ∃ α : Type, ∃ X : Finset α, ∃ 𝓕 : Finset (Finset X),
  (∀ A ∈ 𝓕, A.card = d) ∧  ¬ two_colorable 𝓕 := by
  use Fin (2 * d + 1)
  use univ
  use (Finset.powerset univ).filter (Finset.card · = d)
  simp only [univ_eq_attach, mem_filter, mem_powerset, and_imp, imp_self, implies_true, true_and]
  unfold two_colorable
  push Not
  intro coloring
  by_cases h : d ≤ (Finset.univ.filter (coloring · = 1)).card
  · refine (Finset.exists_subset_card_eq h).imp ?_
    simp +contextual [Finset.subset_iff]
  · simp_all only [Fin.isValue, univ_eq_attach, not_le, mem_filter, mem_powerset, ne_eq,
    Subtype.forall, mem_univ, forall_true_left]
    have : d ≤ (Finset.univ.filter (coloring · = 0)).card := by
      rw [← not_lt]
      intro h_2
      have : ∀ a, coloring a = 1 ↔ coloring a ≠ 0 := by omega
      simp only [this, filter_not, card_sdiff, card_attach, card_univ, Fintype.card_fin] at h
      simp only [attach_eq_univ, Finset.inter_univ] at h
      omega
    refine (Finset.exists_subset_card_eq this).imp ?_
    simp +contextual [Finset.subset_iff]

/-- On `2d - 1` vertices, the family of all `d`-subsets is not two-colorable. -/
theorem not_two_colorable_powersetCard {d : ℕ} (hd : 0 < d) :
    ¬two_colorable ((univ : Finset (↥(univ : Finset (Fin (2 * d - 1))))).powersetCard d) := by
  classical
  rintro ⟨c, hc⟩
  let X : Finset (Fin (2 * d - 1)) := univ
  let s : Finset X := univ.filter (fun v => c v = 0)
  have hparts : s.card + sᶜ.card = 2 * d - 1 := by
    rw [card_compl]
    have h := card_le_univ s
    simp only [Fintype.card_coe, X, card_univ, Fintype.card_fin] at h ⊢
    omega
  have hsubset (t : Finset X) (ht : d ≤ t.card) :
      ∃ A : Finset X, A ⊆ t ∧ A ∈ (univ : Finset X).powersetCard d := by
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq ht
    exact ⟨A, hA, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩
  by_cases hs : d ≤ s.card
  · obtain ⟨A, hA, hmem⟩ := hsubset s hs
    obtain ⟨_, y, _, hy⟩ := hc A hmem
    have hy' := (mem_filter.mp (hA y.property)).2
    omega
  · obtain ⟨A, hA, hmem⟩ := hsubset sᶜ (by omega)
    obtain ⟨x, _, hx, _⟩ := hc A hmem
    have hx' := mem_compl.mp (hA x.property)
    exact hx' (mem_filter.mpr ⟨mem_univ _, hx⟩)

omit [DecidableEq α] in
theorem remark_2 {𝓕 𝓢 : Finset (Finset X)}
  (h₁ : two_colorable 𝓕)  (h₂ : 𝓢 ⊆ 𝓕) : two_colorable 𝓢 := by
  apply h₁.imp ?_
  intro coloring h₃ A Amem
  exact h₃ A (h₂ Amem)


open ENNReal NNReal

protected lemma ENNReal.mul_inv_eq_iff_eq_mul {a b c: ENNReal}
  (h0 : b ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) :
  a * b⁻¹ = c ↔ a = c * b := by
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    lift c to ℝ≥0 using hc
    norm_cast at h0; norm_cast
    apply mul_inv_eq_iff_eq_mul₀ h0

open MeasureTheory

theorem MeasureTheory.measure_biUnion_lt_sum_of_inter {β : Type _}
  [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
  {P : Measure β} [IsFiniteMeasure P] (s : Finset α) (t : α → Finset β)
  (h : ∃ i j : s, i ≠ j ∧  P (t i ∩ t j) ≠ 0)
  : P (s.biUnion t) < ∑ x ∈ s, P (t x) := by
    obtain ⟨i,j,inej,h⟩ := h
    set t' : α → Finset β := (fun x => if x = i then t i \ t j else t x) with tdef
    have eq : s.biUnion t = s.biUnion t' := by
      grind only [= mem_biUnion, = mem_sdiff, cases eager Subtype, cases Or]
    simp only [eq,coe_biUnion, mem_coe, gt_iff_lt]
    apply lt_of_le_of_lt (@MeasureTheory.measure_biUnion_finset_le _ _ _ _ _ P s (fun x => t' x))
    rw [← sum_erase_add s _ i.prop, ← sum_erase_add s _ i.prop]
    apply ENNReal.add_lt_add_of_le_of_lt
    · simp only [ne_eq, sum_eq_top, mem_erase, measure_ne_top, and_false, exists_false,
      not_false_eq_true]
    · apply sum_le_sum
      intro _i idef
      apply MeasureTheory.measure_mono
      grind only [= Set.subset_def, = mem_erase, cases eager Subtype]
    · dsimp [t']
      simp only [↓reduceIte, coe_sdiff]
      rw [← @MeasureTheory.measure_sdiff_add_inter _ _ P (t j) (t i)
        (Set.Finite.measurableSet <| finite_toSet (t j))]
      apply ENNReal.lt_add_right (by apply measure_ne_top) h



theorem theorem_1 {h_d : d ≥ 2} (𝓕 : Finset (Finset X))
  (H_𝓕 : ∀ (A : Finset X), A ∈ 𝓕 → A.card = d)
  : 𝓕.card ≤ 2 ^ (d-1) → two_colorable 𝓕 := by
  intro bnd
  by_cases base :  2 ≤ 𝓕.card
  · have I : Fintype ({ x // x ∈ X } → Fin 2) := (by apply Fintype.ofFinite)
    set P : Measure (X → Fin 2) := (PMF.uniformOfFintype (X → Fin 2)).toMeasure with Pdef
    set E : (Finset X) → Finset (X → Fin 2) :=
      (fun A => {c | ∀ x ∈ A, ∀ y ∈ A, c x = c y}) with Edef
    have probaEA (A : Finset X) (hA : A ∈ 𝓕) : P (E A) = (1 / 2)^(@Nat.cast ℤ _ (d-1)) := by
      have forComp : d ≤ #X := by
        rw [← H_𝓕 A hA] ; convert (card_le_univ A) ; simp only [Fintype.card_coe]
      rw [Pdef, PMF.toMeasure_uniformOfFintype_apply]
      · nth_rw 2 [← Nat.card_eq_fintype_card]
        rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,Fintype.card_coe]
        simp only [coe_sort_coe, Fintype.card_coe]
        have sizeEA : #(E A) = 2 ^ (#X - #A + 1) := by
          have : A.Nonempty := by
            rw [← card_pos, (H_𝓕 A hA)] ; omega
          let S0 : Finset (↥X → Fin 2) := {c ∈ Finset.univ | ∀ x ∈ A, c x = 0}
          let S1 : Finset (↥X → Fin 2) := {c ∈ Finset.univ | ∀ x ∈ A, c x = 1}
          have hdisj : Disjoint S0 S1 := by
            refine Finset.disjoint_left.mpr ?_
            intro c hc₀ hc₁
            obtain ⟨a, ah⟩ := this
            have h0 := (Finset.mem_filter.mp hc₀).2 a ah
            have h1 := (Finset.mem_filter.mp hc₁).2 a ah
            rw [h0] at h1
            revert h1; decide
          have charaEA : E A = S0.disjUnion S1 hdisj := by
            ext c
            simp only [E, S0, S1, mem_filter, mem_univ, true_and, mem_disjUnion]
            constructor
            · intro h
              obtain ⟨a, ha⟩ := this
              by_cases hc0 : c a = 0
              · left; intro x hx
                have := h x hx a ha
                rw [this, hc0]
              · right; intro x hx
                have hca1 : c a = 1 := by
                  have : c a = 0 ∨ c a = 1 := by
                    generalize hc : c a = val
                    fin_cases val <;> simp
                  rcases this with h0 | h1
                  · contradiction
                  · exact h1
                have := h x hx a ha
                rw [this, hca1]
            · rintro (h | h) x hx y hy
              · rw [h x hx, h y hy]
              · rw [h x hx, h y hy]
          have cardComp {i} : #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = i} = 2 ^ (#X - #A) := by
            rw [show #X = Fintype.card X from by simp only [Fintype.card_coe]]
            rw [← card_compl]
            have main : #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = i}
              = Nat.card ({x // x ∈ Aᶜ} → Fin 2) := by
                rw [Nat.card_eq_fintype_card,← card_univ,eq_comm]
                apply card_bij (fun k _ => (fun x => if hx : x ∈ Aᶜ then k ⟨x,hx⟩ else i ))
                · intro k _
                  simp only [Subtype.forall, mem_compl, dite_not, mem_filter, mem_univ,
                    dite_eq_left_iff, true_and]
                  grind
                · intro k _ q _ H
                  rw [funext_iff] at H
                  simp only [mem_compl, dite_not, Subtype.forall] at H
                  funext x
                  specialize H x.val (by simp only [coe_mem])
                  rw [dite_eq_right (by simp only [Subtype.coe_eta] ; exact (mem_compl.mp x.property)),
                    dite_eq_right (by simp only [Subtype.coe_eta] ; exact (mem_compl.mp x.property))] at H
                  convert H
                · intro k kdef
                  use (fun x => k x.val)
                  simp only [mem_compl, dite_eq_ite, ite_not, mem_univ, exists_const]
                  funext x
                  grind only [= mem_filter, mem_univ, cases eager Subtype, cases Or]
            rwa [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] at main
          have hcardS0 : #S0 = #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = 0} := rfl
          have hcardS1 : #S1 = #{c : { x // x ∈ X } → Fin 2 | ∀ x ∈ A, c x = 1} := rfl
          rw [pow_add, pow_one, mul_two, charaEA, card_disjUnion, hcardS0, hcardS1,
            cardComp, cardComp]
        simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
        rw [sizeEA]
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [div_eq_mul_inv, ENNReal.mul_inv_eq_iff_eq_mul (by simp) (by simp) (by simp)
              (by rw [← show (2 : ENNReal)⁻¹ ^ (d-1) =
                2⁻¹ ^ (@Nat.cast ℤ _ (d-1)) from by simp] ; simp)]
        rw [@Nat.cast_sub _ _ 1 d (by omega), Nat.cast_one, ENNReal.inv_zpow' 2 (d-1)]
        rw [show (2 : ENNReal) ^ #X = 2 ^ (#X : ℤ) from by rw [zpow_natCast]]
        rw [show (2 : ENNReal) ^ (#X - #A + 1) =
            2 ^ (@Nat.cast ℤ _ (#X - #A + 1)) from by rw [zpow_natCast]]
        rw [← ENNReal.zpow_add (by simp) (by simp)]
        rw [neg_sub, H_𝓕 A hA]
        congr 1
        simp only [Nat.cast_add, Nat.cast_one, @Nat.cast_sub _ _ d #X forComp]
        ring
      · exact Set.Finite.measurableSet <| finite_toSet (E A)
    have unionBound : P (𝓕.biUnion E) < ∑ A ∈ 𝓕, P (E A) := by
      apply MeasureTheory.measure_biUnion_lt_sum_of_inter
      obtain ⟨Ah,Ahdef,Ahprop⟩ := exists_subset_card_eq base
      obtain ⟨x,y,xney,Aha⟩ := card_eq_two.mp Ahprop
      rw [Aha] at Ahdef
      use ⟨x, Ahdef (by simp only [mem_insert, mem_singleton, true_or])⟩
      use ⟨y, Ahdef (by simp only [mem_insert, mem_singleton, or_true])⟩
      simp only [ne_eq, Subtype.mk.injEq]
      refine' ⟨xney,_⟩
      simp only [Pdef, PMF.toMeasure_apply_fintype, sum_eq_zero_iff, mem_univ,
        Set.indicator_apply_eq_zero, Set.mem_inter_iff, mem_coe, PMF.uniformOfFintype_apply,
        ENNReal.inv_eq_zero, natCast_ne_top, imp_false, not_and, forall_const, not_forall,
        Decidable.not_not]
      use (fun _ => 0)
      grind only [= subset_iff, = mem_filter, mem_univ, cases eager Subtype, cases Or]
    rw [sum_congr rfl probaEA,sum_const] at unionBound
    replace unionBound := lt_of_lt_of_le unionBound
      (smul_le_smul_of_nonneg_right bnd (by simp only [one_div, zpow_natCast, zero_le]))
    simp only [one_div, zpow_natCast, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] at unionBound
    rw [← ENNReal.inv_pow, ENNReal.mul_inv_cancel (Ne.symm (NeZero.ne' (2 ^ (d - 1))))
      (Ne.symm (not_eq_of_beq_eq_false rfl))] at unionBound
    rw [← @prob_add_prob_compl _ _ P (𝓕.biUnion E) _ (by exact Finset.measurableSet (𝓕.biUnion E)),
      add_comm, ← coe_compl] at unionBound
    replace unionBound := ENNReal.sub_lt_of_lt_add (le_refl _) unionBound
    rw [tsub_self,Pdef,PMF.toMeasure_apply_finset,
      sum_congr rfl (fun x _ => PMF.uniformOfFintype_apply x), sum_const] at unionBound
    simp only [nsmul_eq_mul, CanonicallyOrderedAdd.mul_pos, Nat.cast_pos, card_pos, ENNReal.inv_pos,
      ne_eq, natCast_ne_top, not_false_eq_true, and_true] at unionBound
    obtain ⟨c,cdef⟩ := unionBound
    use c
    intro A Adef
    simp only [mem_compl, mem_biUnion, not_exists, not_and] at cdef
    specialize cdef A Adef
    simp only [Edef, mem_filter, mem_univ, true_and, not_forall] at cdef
    obtain ⟨a,adef,b,bdef,neq⟩ := cdef
    set Q := (c a) with Qdef
    -- fin_cases Q --fails ...
    rcases (show Q = 0 ∨ Q = 1 from by grind) with K | K
    · use ⟨a,adef⟩
      use ⟨b,bdef⟩
      grind only [cases eager Subtype]
    · use ⟨b,bdef⟩
      use ⟨a,adef⟩
      grind only [cases eager Subtype]
  · simp only [not_le] at base
    interval_cases q : 𝓕.card
    · use (fun _ => 0)
      intro A ohno
      exact False.elim ((card_ne_zero_of_mem ohno) q)
    · obtain ⟨A,Adef⟩ := card_eq_one.mp q
      rw [Adef]
      specialize H_𝓕 A (by rw [Adef] ; exact mem_singleton_self _)
      rw [← H_𝓕] at h_d
      obtain ⟨Ah,Ahdef,Ahprop⟩ := exists_subset_card_eq h_d
      obtain ⟨x,y,xney,Aha⟩ := card_eq_two.mp Ahprop
      rw [Aha] at Ahdef
      use (fun z => if z = x then 0 else 1)
      intro B Bdef
      rw [mem_singleton] at Bdef
      rw [← Bdef] at Ahdef
      use ⟨x, Ahdef (by simp only [mem_insert, mem_singleton, true_or])⟩
      use ⟨y, Ahdef (by simp only [mem_insert, mem_singleton, or_true])⟩
      simp only [↓reduceIte, Fin.isValue, ite_eq_right_iff, zero_ne_one, imp_false, true_and]
      exact ne_comm.mp xney


/-- The smallest size of a uniform family that is not two-colorable. -/
noncomputable def propertyBNumber (d : ℕ) : ℕ :=
  sInf {m | ∃ (V : Type) (X : Finset V) (𝓕 : Finset (Finset X)),
    𝓕.card = m ∧ (∀ A ∈ 𝓕, A.card = d) ∧ ¬two_colorable 𝓕}

/-- The minimum-size formulation of Theorem 1. -/
theorem two_pow_lt_propertyBNumber {d : ℕ} (hd : 2 ≤ d) :
    2 ^ (d - 1) < propertyBNumber d := by
  classical
  have hex : {m | ∃ (V : Type) (X : Finset V) (𝓕 : Finset (Finset X)),
      𝓕.card = m ∧ (∀ A ∈ 𝓕, A.card = d) ∧ ¬two_colorable 𝓕}.Nonempty := by
    obtain ⟨V, X, 𝓕, hcard, hbad⟩ := remark_1 (d := d)
    exact ⟨𝓕.card, V, X, 𝓕, rfl, hcard, hbad⟩
  obtain ⟨V, X, 𝓕, hm, hcard, hbad⟩ := Nat.sInf_mem hex
  change 𝓕.card = propertyBNumber d at hm
  rw [← hm]
  exact lt_of_not_ge fun h => hbad (theorem_1 (h_d := hd) 𝓕 hcard h)

/-! Ramsey Numbers and Theorem 2-/

/--
A complete graph `G` on `N` vertices has the Ramsey property `R(m, n)`, if for each two-coloring of
the edges of `G`, either there is a complete subgraph on `m` vertices  of the first color, or there
is a complete subgraph on `n` vertices in the second color. -/
@[nolint defsWithUnderscore]
def ramsey_property (m n : ℕ) (N : ℕ) :=
  ∀ c : (completeGraph (Fin N)).edgeSet → Fin 2,
  ( ∃ g : completeGraph (Fin m) →g completeGraph (Fin N), ∀ e : (completeGraph (Fin m)).edgeSet,
      c (g.mapEdgeSet e) = 0 ) ∨
  ( ∃ h : completeGraph (Fin n) →g completeGraph (Fin N), ∀ e : (completeGraph (Fin n)).edgeSet,
    c (h.mapEdgeSet e) = 1 )


/-- The binomial bound follows by splitting the remaining vertices into neighbors
and non-neighbors of a chosen vertex. The indices are the clique sizes minus one. -/
private theorem ramsey_binomial_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) (s : Finset V) (hs : (a + b).choose a ≤ s.card) :
    (∃ t ⊆ s, G.IsNClique (a + 1) t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique (b + 1) t) := by
  classical
  induction a generalizing b s with
  | zero =>
    obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hs)
    exact Or.inl ⟨{v}, singleton_subset_iff.mpr hv, isNClique_one.mpr ⟨v, rfl⟩⟩
  | succ a ih =>
    induction b generalizing s with
    | zero =>
      obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hs)
      exact Or.inr ⟨{v}, singleton_subset_iff.mpr hv, isNClique_one.mpr ⟨v, rfl⟩⟩
    | succ b ihb =>
      have hchoose : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega, Nat.choose_succ_succ]
        congr 2; omega
      have hp : 0 < (a + 1 + (b + 1)).choose (a + 1) :=
        Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ := card_pos.mp (hp.trans_le hs)
      let r := (s.erase v).filter (G.Adj v)
      let u := (s.erase v).filter (fun w => ¬G.Adj v w)
      have hparts : r.card + u.card = s.card - 1 := by
        dsimp [r, u]
        rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hsub {t : Finset V} (ht : t ⊆ s.erase v) : insert v t ⊆ s :=
        insert_subset hv (ht.trans (erase_subset _ _))
      by_cases hr : (a + (b + 1)).choose a ≤ r.card
      · rcases ih (b + 1) r hr with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · have ht' := ht.trans (filter_subset _ _)
          exact Or.inl ⟨insert v t, hsub ht', hc.insert
            (fun w hw => (mem_filter.mp (ht hw)).2)⟩
        · exact Or.inr ⟨t, ht.trans ((filter_subset _ _).trans (erase_subset _ _)), hc⟩
      · have hu : (a + 1 + b).choose (a + 1) ≤ u.card := by omega
        rcases ihb u hu with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · exact Or.inl ⟨t, ht.trans ((filter_subset _ _).trans (erase_subset _ _)), hc⟩
        · have ht' := ht.trans (filter_subset _ _)
          exact Or.inr ⟨insert v t, hsub ht', hc.insert (fun w hw =>
            (compl_adj _ _ _).mpr ⟨(mem_erase.mp (ht' hw)).1.symm,
              (mem_filter.mp (ht hw)).2⟩)⟩

private theorem monochromatic_copy {N k : ℕ}
    (c : (completeGraph (Fin N)).edgeSet → Fin 2) (i : Fin 2)
    {G : SimpleGraph (Fin N)} {t : Finset (Fin N)} (ht : G.IsNClique k t)
    (hcolor : ∀ {v w}, (h : G.Adj v w) →
      c ⟨s(v, w), h.ne⟩ = i) :
    ∃ g : completeGraph (Fin k) →g completeGraph (Fin N),
      ∀ e : (completeGraph (Fin k)).edgeSet, c (g.mapEdgeSet e) = i := by
  let f := (Fintype.equivFinOfCardEq (by simpa using ht.card_eq : Fintype.card t = k)).symm
  let g : completeGraph (Fin k) →g completeGraph (Fin N) :=
    ⟨fun u => (f u).val, fun h => fun he => h (f.injective (Subtype.ext he))⟩
  refine ⟨g, ?_⟩
  intro e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h v w =>
    have hvw : v ≠ w := he
    exact hcolor (ht.isClique (f v).property (f w).property
      (fun heq => hvw (f.injective (Subtype.ext heq))))

/-- A complete graph on the binomial number of vertices has the Ramsey property. -/
theorem ramsey_property_choose (a b : ℕ) :
    ramsey_property (a + 1) (b + 1) ((a + b).choose a) := by
  intro c
  let G := fromEdgeSet {e | ∃ h, c ⟨e, h⟩ = 0}
  have red {v w} (h : G.Adj v w) : c ⟨s(v, w), h.ne⟩ = 0 := by
    change (∃ h, c ⟨s(v, w), h⟩ = 0) ∧ v ≠ w at h
    obtain ⟨⟨_, hred⟩, _⟩ := h
    exact hred
  have blue {v w} (h : Gᶜ.Adj v w) : c ⟨s(v, w), h.ne⟩ = 1 := by
    have hn : c ⟨s(v, w), h.ne⟩ ≠ 0 := by
      intro hred
      exact ((compl_adj _ _ _).mp h).2 ⟨⟨h.ne, hred⟩, h.ne⟩
    omega
  rcases ramsey_binomial_aux G a b univ (by simp) with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact Or.inl (monochromatic_copy c 0 ht red)
  · exact Or.inr (monochromatic_copy c 1 ht blue)

lemma ramsey_exists (m n : ℕ) (h_m : m ≥ 2) (h_n : n ≥ 2) :
    ∃ N, ramsey_property m n N := by
  have hm : m - 1 + 1 = m := by omega
  have hn : n - 1 + 1 = n := by omega
  exact ⟨_, hm ▸ hn ▸ ramsey_property_choose (m - 1) (n - 1)⟩

/-- The minimum size of a complete graph with the given Ramsey property. -/
noncomputable def ramsey (m n : ℕ) : ℕ := sInf {N | ramsey_property m n N}

theorem ramsey_le_choose (a b : ℕ) :
    ramsey (a + 1) (b + 1) ≤ (a + b).choose a :=
  Nat.sInf_le (ramsey_property_choose a b)

/-- Interchanging the colors interchanges the two Ramsey targets. -/
theorem ramsey_property_symm {m n N : ℕ} (h : ramsey_property m n N) :
    ramsey_property n m N := by
  intro c
  let swap e : Fin 2 := if c e = 0 then 1 else 0
  rcases h swap with ⟨g, hg⟩ | ⟨g, hg⟩
  · refine Or.inr ⟨g, fun e => ?_⟩
    have he := hg e
    by_cases hzero : c (g.mapEdgeSet e) = 0
    · simp [swap, hzero] at he
    · omega
  · refine Or.inl ⟨g, fun e => ?_⟩
    have he := hg e
    by_contra hzero
    simp [swap, hzero] at he

theorem ramsey_symm (m n : ℕ) : ramsey m n = ramsey n m := by
  unfold ramsey
  congr 1
  ext N
  exact ⟨ramsey_property_symm, ramsey_property_symm⟩

theorem ramsey_diagonal_le_two_pow (k : ℕ) (hk : 2 ≤ k) :
    ramsey k k ≤ 2 ^ (2 * k - 3) := by
  have h := ramsey_le_choose (k - 1) (k - 1)
  rw [show k - 1 + 1 = k by omega,
    show k - 1 + (k - 1) = (2 * k - 3) + 1 by omega] at h
  exact h.trans (Nat.choose_succ_le_two_pow _ _)

/-! ### The Mycielski construction and the alteration argument -/

/-- The Mycielski construction. The left copy contains the original vertices,
the right copy contains their shadows, and `none` is the new vertex. -/
def mycielski {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option (V ⊕ V)) where
  Adj
    | some (.inl v), some (.inl w) => G.Adj v w
    | some (.inl v), some (.inr w) => G.Adj v w
    | some (.inr v), some (.inl w) => G.Adj v w
    | none, some (.inr _) => True
    | some (.inr _), none => True
    | _, _ => False
  symm := by
    constructor
    rintro (_ | (_ | _)) (_ | (_ | _)) h
    all_goals first | exact Adj.symm (G := G) h | exact h
  loopless := by
    constructor
    rintro (_ | (_ | _))
    all_goals first | exact G.irrefl | exact id

/-- The construction preserves triangle-freeness. -/
theorem mycielski_cliqueFree {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    (mycielski G).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> rcases c with _ | (c | c)
  all_goals first | exact False.elim hab | exact False.elim hbc | exact False.elim hac |
    exact hG _ (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- A coloring with `k` colors extends to the Mycielski graph with one new color. -/
theorem mycielski_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.Colorable k) : (mycielski G).Colorable (k + 1) := by
  obtain ⟨C⟩ := hG
  let color : Option (V ⊕ V) → Fin (k + 1)
    | none => Fin.last k
    | some (.inl v) => (C v).castSucc
    | some (.inr v) => (C v).castSucc
  refine ⟨Coloring.mk color ?_⟩
  rintro (_ | (a | a)) (_ | (b | b)) hab
  all_goals first | exact False.elim hab | exact (Fin.castSucc_ne_last _).symm |
    exact Fin.castSucc_ne_last _ | exact fun h => C.valid hab (Fin.castSucc_injective k h)

/-- Recolor each original vertex carrying the apex color with its shadow's color.
The resulting coloring omits the apex color. -/
theorem colorable_of_mycielski_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : (mycielski G).Colorable (k + 1)) : G.Colorable k := by
  classical
  obtain ⟨C⟩ := hG
  let apex := C none
  let original (v : V) := C (some (.inl v))
  let shadow (v : V) := C (some (.inr v))
  have hshadow (v : V) : shadow v ≠ apex := C.valid (show (mycielski G).Adj
    (some (.inr v)) none from trivial)
  let color (v : V) : {i : Fin (k + 1) // i ≠ apex} :=
    if h : original v = apex then ⟨shadow v, hshadow v⟩ else ⟨original v, h⟩
  have hcard : Fintype.card {i : Fin (k + 1) // i ≠ apex} = k := by
    rw [Fintype.card_subtype_compl]
    simp
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨Coloring.mk (fun v => e (color v)) ?_⟩
  intro v w hvw he
  have he' := congrArg Subtype.val (e.injective he)
  have hoo : original v ≠ original w := C.valid (show (mycielski G).Adj
    (some (.inl v)) (some (.inl w)) from hvw)
  have hos : original v ≠ shadow w := C.valid (show (mycielski G).Adj
    (some (.inl v)) (some (.inr w)) from hvw)
  have hso : shadow v ≠ original w := C.valid (show (mycielski G).Adj
    (some (.inr v)) (some (.inl w)) from hvw)
  by_cases hv : original v = apex <;> by_cases hw : original w = apex
  · exact hoo (hv.trans hw.symm)
  · exact hso (by simpa [color, hv, hw] using he')
  · exact hos (by simpa [color, hv, hw] using he')
  · exact hoo (by simpa [color, hv, hw] using he')

/-- Iterated Mycielski graphs give finite triangle-free graphs of every
chromatic number at least two. -/
theorem exists_triangleFree_chromaticNumber (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  suffices ∀ j : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ G.Colorable (j + 2) ∧ ¬G.Colorable (j + 1) by
    obtain ⟨V, hV, G, hfree, hyes, hno⟩ := this (k - 2)
    have heq : k - 2 + 1 + 1 = k := by omega
    refine ⟨V, hV, G, hfree, ?_⟩
    rw [← heq, Nat.cast_add, Nat.cast_one, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨hyes, hno⟩
  intro j
  induction j with
  | zero =>
    have hχ : (⊤ : SimpleGraph (Fin 2)).chromaticNumber = 2 := by
      simp [chromaticNumber_top]
    refine ⟨Fin 2, inferInstance, ⊤, cliqueFree_of_card_lt (by simp), ?_⟩
    exact chromaticNumber_eq_iff_colorable_not_colorable.mp hχ
  | succ j ih =>
    obtain ⟨V, hV, G, hfree, hyes, hno⟩ := ih
    refine ⟨Option (V ⊕ V), inferInstance, mycielski G, mycielski_cliqueFree hfree,
      mycielski_colorable hyes, ?_⟩
    exact fun h => hno (colorable_of_mycielski_colorable h)

/-- Delete at most one vertex for each distinct support of a short cycle.
Every cycle in the remaining induced graph has length greater than `k`. -/
theorem delete_short_cycles {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (supports : Finset (Finset V)) (hne : ∀ s ∈ supports, s.Nonempty)
    (hcover : ∀ (v : V) (w : G.Walk v v),
      w.IsCycle → w.length ≤ k → w.support.toFinset ∈ supports) :
    ∃ deleted : Finset V, deleted.card ≤ supports.card ∧
      (k : ℕ∞) < (G.induce {v | v ∉ deleted}).egirth := by
  classical
  let chooseVertex : supports → V := fun s => (hne s s.property).choose
  let deleted := supports.attach.image chooseVertex
  refine ⟨deleted, card_image_le.trans_eq card_attach, ?_⟩
  let H := G.induce {v | v ∉ deleted}
  let incl : H →g G := ⟨Subtype.val, fun h => h⟩
  have hinj : Function.Injective incl := Subtype.val_injective
  have hlong : ((k + 1 : ℕ) : ℕ∞) ≤ H.egirth := by
    apply le_egirth.mpr
    intro v w hw
    simp only [Nat.cast_le]
    by_contra! hlen
    have hs := hcover v.val (w.map incl) (hw.map hinj)
      (by simpa using Nat.le_of_lt_succ hlen)
    let s : supports := ⟨(w.map incl).support.toFinset, hs⟩
    have hmem : chooseVertex s ∈ (w.map incl).support := by
      exact List.mem_toFinset.mp (hne s s.property).choose_spec
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨u, _, hu⟩ := hmem
    apply u.property
    change incl u ∈ deleted
    rw [hu]
    exact mem_image.mpr ⟨s, mem_attach _ _, rfl⟩
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hlong

/-- The alteration step of Theorem 3. If small independent sets and few
short-cycle supports occur together, deleting a vertex from each support
leaves a graph of large chromatic number and large girth. -/
theorem chromatic_girth_after_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k r : ℕ) (supports : Finset (Finset V))
    (hne : ∀ s ∈ supports, s.Nonempty)
    (hcover : ∀ (v : V) (w : G.Walk v v),
      w.IsCycle → w.length ≤ k → w.support.toFinset ∈ supports)
    (hind : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ r)
    (hsize : k * r + supports.card < Fintype.card V) :
    ∃ deleted : Finset V, let H := G.induce {v | v ∉ deleted}
      (k : ℕ∞) < H.chromaticNumber ∧ (k : ℕ∞) < H.egirth := by
  classical
  obtain ⟨deleted, hcard, hgirth⟩ := delete_short_cycles G k supports hne hcover
  let U : Set V := {v | v ∉ deleted}
  let H := G.induce U
  refine ⟨deleted, ?_, hgirth⟩
  apply lt_of_not_ge
  intro hχ
  obtain ⟨color⟩ := chromaticNumber_le_iff_colorable.mp hχ
  have hfiber (i : Fin k) (_ : i ∈ univ) :
      ((univ : Finset U).filter (fun v => color v = i)).card ≤ r := by
    let s := (univ : Finset U).filter (fun v => color v = i)
    let e : U ↪ V := Function.Embedding.subtype _
    have hind' : G.IsIndepSet (s.map e : Set V) := by
      intro a ha b hb _ hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp (mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := mem_map.mp (mem_coe.mp hb)
      exact color.valid (show H.Adj a' b' from hab)
        ((mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm)
    simpa [s] using hind (s.map e) hind'
  have hU : Fintype.card U ≤ r * k := by
    simpa using card_le_mul_card_image_of_maps_to
      (f := fun u : U => color u) (s := univ) (t := univ) (by simp) r hfiber
  have hU' : Fintype.card U = Fintype.card V - deleted.card := by
    rw [Fintype.card_subtype]
    change (univ.filter (· ∉ deleted)).card = _
    rw [show (univ.filter (· ∉ deleted)) = deletedᶜ by ext v; simp, card_compl]
  rw [hU', mul_comm] at hU
  omega

open ProbabilityTheory unitInterval

private theorem measure_bernoulli_contains {V : Type*} (p : I) (s : Finset V) :
    setBer((Set.univ : Set V), p) {t | (s : Set V) ⊆ t} =
      (toNNReal p : ℝ≥0∞) ^ s.card := by
  classical
  rw [setBernoulli_apply']
  have hevent :
      (fun f : V → Prop => {i | f i}) ⁻¹' {t | (s : Set V) ⊆ t} =
        cylinder (α := fun _ : V => Prop) s {fun _ => True} := by
    ext f
    simp [mem_cylinder, Finset.restrict_def, funext_iff, Set.subset_def]
  rw [hevent]
  simp [Measure.infinitePi_cylinder]

private theorem measure_bernoulli_avoids {V : Type*} (p : I) (s : Finset V) :
    setBer((Set.univ : Set V), p) {t | (s : Set V) ⊆ tᶜ} =
      (toNNReal (σ p) : ℝ≥0∞) ^ s.card := by
  classical
  rw [setBernoulli_apply']
  have hevent :
      (fun f : V → Prop => {i | f i}) ⁻¹' {t | (s : Set V) ⊆ tᶜ} =
        cylinder (α := fun _ : V => Prop) s {fun _ => False} := by
    ext f
    simp [mem_cylinder, Finset.restrict_def, funext_iff, Set.subset_def]
  rw [hevent]
  simp [Measure.infinitePi_cylinder]

/-- The edges of the complete graph whose two endpoints belong to `s`. -/
private noncomputable def cliqueEdges {N : ℕ} (s : Finset (Fin N)) :
    Finset (completeGraph (Fin N)).edgeSet := by
  classical
  exact univ.filter (fun e => e.val ∈ s.sym2)

private theorem card_cliqueEdges {N : ℕ} (s : Finset (Fin N)) :
    (cliqueEdges s).card = s.card.choose 2 := by
  classical
  let G := completeGraph (Fin N)
  have heq : (G.induce (s : Set (Fin N))) = (⊤ : SimpleGraph ↥s) := by
    ext a b
    exact Subtype.coe_injective.ne_iff
  have hinter : (cliqueEdges s).card = (G.edgeFinset ∩ s.sym2).card := by
    let emb : G.edgeSet ↪ Sym2 (Fin N) := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← card_map emb]
    congr 1
    ext e
    simp only [mem_map, cliqueEdges, mem_filter, mem_univ, true_and, mem_inter,
      mem_edgeFinset, emb, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨⟨e', he'⟩, h, rfl⟩; exact ⟨he', h⟩,
      fun ⟨he, hs⟩ => ⟨⟨e, he⟩, hs, rfl⟩⟩
  calc
    (cliqueEdges s).card = (G.edgeFinset ∩ s.sym2).card := hinter
    _ = (G.induce (s : Set (Fin N))).edgeFinset.card := by
      have h := congrArg Finset.card
        (map_edgeFinset_induce (G := G) (s := (s : Set (Fin N)))).symm
      rw [card_map] at h
      simp only [Finset.toFinset_coe] at h
      convert h using 2; ext e; simp
    _ = s.card.choose 2 := by
      have eqCard (H : SimpleGraph ↥s) [Fintype H.edgeSet] :
          H.edgeFinset.card = Nat.card H.edgeSet := by
        simp [edgeFinset, Nat.card_eq_fintype_card]
      rw [eqCard, heq, Nat.card_eq_fintype_card, ← Set.toFinset_card,
        ← edgeFinset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private theorem cliqueEdges_range {N k : ℕ}
    (g : completeGraph (Fin k) →g completeGraph (Fin N)) :
    ∃ s : Finset (Fin N), s.card = k ∧
      ∀ e ∈ cliqueEdges s, ∃ e' : (completeGraph (Fin k)).edgeSet, g.mapEdgeSet e' = e := by
  classical
  have hg : Function.Injective g := fun _ _ h => by
    by_contra hn
    exact (g.map_rel (show (completeGraph (Fin k)).Adj _ _ from hn)) h
  let s := univ.map (⟨g, hg⟩ : Fin k ↪ Fin N)
  refine ⟨s, by simp [s], ?_⟩
  rintro ⟨e, he⟩ hemem
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := he
    have h : a ∈ s ∧ b ∈ s :=
      mk_mem_sym2_iff.mp ((mem_filter.mp hemem).2)
    obtain ⟨x, _, rfl⟩ := mem_map.mp h.1
    obtain ⟨y, _, rfl⟩ := mem_map.mp h.2
    exact ⟨⟨s(x, y), fun h => hab (congrArg g h)⟩, rfl⟩

/-- The union bound for the two monochromatic colors on each `k`-set. -/
theorem not_ramsey_property_of_union_bound {N k : ℕ}
    (hbound : 2 * (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k.choose 2 < 1) :
    ¬ramsey_property k k N := by
  classical
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let E := (completeGraph (Fin N)).edgeSet
  let μ := setBer((Set.univ : Set E), p)
  let subsets := (univ : Finset (Fin N)).powersetCard k
  let red (s : Finset (Fin N)) : Set (Set E) := {t | (cliqueEdges s : Set E) ⊆ t}
  let blue (s : Finset (Fin N)) : Set (Set E) := {t | (cliqueEdges s : Set E) ⊆ tᶜ}
  have hp : toNNReal (σ p) = toNNReal p := by
    congr 1
    apply Subtype.ext
    norm_num [p, unitInterval.symm]
  have hred (s) (hs : s ∈ subsets) : μ (red s) = (toNNReal p : ℝ≥0∞) ^ k.choose 2 := by
    rw [show μ (red s) = _ from measure_bernoulli_contains p (cliqueEdges s),
      card_cliqueEdges, (mem_powersetCard.mp hs).2]
  have hblue (s) (hs : s ∈ subsets) : μ (blue s) = (toNNReal p : ℝ≥0∞) ^ k.choose 2 := by
    rw [show μ (blue s) = _ from measure_bernoulli_avoids p (cliqueEdges s),
      hp, card_cliqueEdges, (mem_powersetCard.mp hs).2]
  have hcard : subsets.card = N.choose k := by simp [subsets]
  let bad := (⋃ s ∈ subsets, red s) ∪ (⋃ s ∈ subsets, blue s)
  have hbad : μ bad < 1 := by
    calc
      μ bad ≤ (∑ s ∈ subsets, μ (red s)) + ∑ s ∈ subsets, μ (blue s) :=
        (measure_union_le _ _).trans (add_le_add
          (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _))
      _ = 2 * (N.choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) ^ k.choose 2 := by
        rw [sum_congr rfl hred, sum_congr rfl hblue, sum_const, nsmul_eq_mul, hcard]
        ring
      _ < 1 := by
        apply (ENNReal.toReal_lt_toReal (by finiteness) (by simp)).mp
        simpa [p, ENNReal.toReal_mul] using hbound
  intro hall
  have hfull : bad = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    let c : E → Fin 2 := fun e => if e ∈ t then 0 else 1
    rcases hall c with ⟨g, hg⟩ | ⟨g, hg⟩
    · obtain ⟨s, hs, hsupp⟩ := cliqueEdges_range g
      apply Or.inl
      refine Set.mem_iUnion₂.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, ?_⟩
      intro e he
      obtain ⟨e', rfl⟩ := hsupp e he
      by_contra hn
      simpa [c, hn] using hg e'
    · obtain ⟨s, hs, hsupp⟩ := cliqueEdges_range g
      apply Or.inr
      refine Set.mem_iUnion₂.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, ?_⟩
      intro e he h
      obtain ⟨e', rfl⟩ := hsupp e he
      simpa [c, h] using hg e'
  rw [hfull, measure_univ] at hbad
  exact (lt_irrefl _ hbad)

/-- The graph obtained by retaining the selected edges of the complete graph. -/
def sampledGraph {n : ℕ} (t : Set (completeGraph (Fin n)).edgeSet) :
    SimpleGraph (Fin n) :=
  fromEdgeSet (Subtype.val '' t)

/-- The union bound for the existence of an independent set of size `r`
in the random graph on `n` vertices with edge-retention probability `p`. -/
theorem measure_sampledGraph_independent_set_le {n r : ℕ} (p : I) :
    setBer(Set.univ, p)
        {t | ∃ s : Finset (Fin n), s.card = r ∧ (sampledGraph t).IsIndepSet (s : Set (Fin n))}
      ≤ (n.choose r : ℝ≥0∞) * (toNNReal (σ p) : ℝ≥0∞) ^ r.choose 2 := by
  classical
  let subsets := (univ : Finset (Fin n)).powersetCard r
  let bad (s : Finset (Fin n)) : Set (Set (completeGraph (Fin n)).edgeSet) :=
    {t | (cliqueEdges s : Set _) ⊆ tᶜ}
  have hevent : {t | ∃ s : Finset (Fin n),
      s.card = r ∧ (sampledGraph t).IsIndepSet (s : Set (Fin n))} ⊆ ⋃ s ∈ subsets, bad s := by
    rintro t ⟨s, hs, hind⟩
    refine Set.mem_iUnion₂.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, ?_⟩
    rintro ⟨e, he⟩ hemem ht
    induction e using Sym2.ind with
    | h v w =>
      have hne : v ≠ w := he
      have hvw : v ∈ s ∧ w ∈ s := mk_mem_sym2_iff.mp (mem_filter.mp hemem).2
      exact hind hvw.1 hvw.2 hne ⟨⟨⟨s(v, w), he⟩, ht, rfl⟩, hne⟩
  apply (measure_mono hevent).trans
  apply (measure_biUnion_finset_le _ _).trans
  have hmeasure (s) (hs : s ∈ subsets) :
      setBer(Set.univ, p) (bad s) = (toNNReal (σ p) : ℝ≥0∞) ^ r.choose 2 := by
    change setBer(Set.univ, p) {t | (cliqueEdges s : Set (completeGraph (Fin n)).edgeSet) ⊆ tᶜ} = _
    rw [measure_bernoulli_avoids, card_cliqueEdges, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl hmeasure, sum_const, nsmul_eq_mul]
  simp [subsets]

private theorem two_mul_choose_two_succ (j : ℕ) :
    2 * (j + 1).choose 2 = (j + 1) * j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right]
    nlinarith

private theorem ramsey_union_bound_numeric {N k : ℕ} (hk : 2 ≤ k)
    (hN : (N : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2)) :
    2 * (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k.choose 2 < 1 := by
  by_cases hsmall : k < 4
  · have hNk : N < k := by
      interval_cases k
      · norm_num [show (2 : ℝ) / 2 = (1 : ℕ) by norm_num, Real.rpow_natCast] at hN
        omega
      · have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = 8 := by
          rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
          norm_num [show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        by_contra! hn
        have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hn
        have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (h3.trans hN.le) 2
        change (3 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) at hle
        rw [hsq] at hle
        norm_num at hle
    simp [Nat.choose_eq_zero_of_lt hNk]
  have h4 : 4 ≤ k := by omega
  have hfac : (2 : ℝ) ^ (k - 1 : ℕ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast (show 2 ^ (k - 1) ≤ k.factorial by
      simpa [show 1 + (k - 1) = k by omega] using
        (Nat.factorial_mul_pow_le_factorial (m := 1) (n := k - 1)))
  have he : (k : ℝ) / 2 * k = (k.choose 2 : ℝ) + (k : ℝ) / 2 := by
    have hh := two_mul_choose_two_succ (k - 1)
    rw [show k - 1 + 1 = k by omega] at hh
    have hh' : (2 : ℝ) * (k.choose 2 : ℝ) = k * (k - 1 : ℕ) := by exact_mod_cast hh
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hh'
    linarith
  have hp : (N : ℝ) ^ k < (2 : ℝ) ^ k.choose 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (k.choose 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← he,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact pow_lt_pow_left₀ hN (by positivity) (by omega)
  have hkpow : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (k.factorial : ℝ) / 2 := by
    have hle : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ (k - 2 : ℕ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hk' : (4 : ℝ) ≤ k := by exact_mod_cast h4
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      linarith
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ] at hfac
    linarith
  have hlim : (N.choose k : ℝ) < (2 : ℝ) ^ k.choose 2 / 2 := by
    refine (Nat.choose_le_pow_div k N).trans_lt ?_
    apply (div_lt_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr
    calc
      (N : ℝ) ^ k < (2 : ℝ) ^ k.choose 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := hp
      _ ≤ (2 : ℝ) ^ k.choose 2 * ((k.factorial : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hkpow (by positivity)
      _ = (2 : ℝ) ^ k.choose 2 / 2 * k.factorial := by ring
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

/-- Theorem 2. Erdős's diagonal Ramsey lower bound. -/
theorem ramsey_ge_two_rpow_half (k : ℕ) (hk : 2 ≤ k) :
    ((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) ≤ (ramsey k k : ℝ) := by
  by_contra! h
  exact not_ramsey_property_of_union_bound (ramsey_union_bound_numeric hk h)
    (Nat.sInf_mem (ramsey_exists k k hk hk))

private theorem integral_bernoulli_contains {V : Type*} [Finite V] (p : I) (s : Finset V) :
    (∫ t, ({t | (s : Set V) ⊆ t} : Set (Set V)).indicator (fun _ => (1 : ℝ)) t
      ∂setBer(Set.univ, p)) = (p : ℝ) ^ s.card := by
  classical
  rw [integral_indicator_const 1 .of_discrete, measureReal_def, measure_bernoulli_contains]
  simp

/-- The final numerical step of the crossing lemma. Here `x` counts crossings,
and the hypothesis is the inequality obtained by sampling vertices independently
with retention probability `p`. -/
theorem crossing_bound_of_sampling {n m x : ℝ} (hn : 0 < n) (hm : 4 * n ≤ m)
    (hsample : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ p ^ 4 * x - p ^ 2 * m + 3 * p * n) :
    m ^ 3 / (64 * n ^ 2) ≤ x := by
  have hm' : 0 < m := by linarith
  let p := 4 * n / m
  have hp : 0 < p := div_pos (by positivity) hm'
  have hpm : p * m = 4 * n := div_mul_cancel₀ _ hm'.ne'
  have h := hsample p hp.le ((div_le_one hm').mpr hm)
  have hfactor : 0 ≤ p * (p ^ 3 * x - n) := by
    calc
      0 ≤ p ^ 4 * x - p ^ 2 * m + 3 * p * n := h
      _ = p * (p ^ 3 * x - n) := by
        linear_combination -p * hpm
  have hg : n ≤ p ^ 3 * x := sub_nonneg.mp (nonneg_of_mul_nonneg_right hfactor hp)
  apply (div_le_iff₀ (show 0 < 64 * n ^ 2 by positivity)).mpr
  have hscale := mul_le_mul_of_nonneg_left hg (show 0 ≤ m ^ 3 by positivity)
  have heq : m ^ 3 * p ^ 3 = 64 * n ^ 3 := by
    rw [← mul_pow, mul_comm m p, hpm]
    ring
  rw [← mul_assoc, heq] at hscale
  have hcancel : n * m ^ 3 ≤ n * (x * (64 * n ^ 2)) := by
    convert hscale using 1 <;> ring
  exact le_of_mul_le_mul_left hcancel hn

/-- Count the objects whose entire vertex support survives. Indexing objects
separately allows different crossings to have the same four-vertex support. -/
noncomputable def retainedCount {V J : Type*} (indices : Finset J)
    (support : J → Finset V) (selected : Set V) : ℝ :=
  ∑ j ∈ indices, ({t | (support j : Set V) ⊆ t} : Set (Set V)).indicator (fun _ => (1 : ℝ)) selected

private theorem integrable_retainedCount {V J : Type*} [Finite V]
    (p : I) (indices : Finset J) (support : J → Finset V) :
    Integrable (retainedCount indices support) setBer(Set.univ, p) := by
  unfold retainedCount
  apply integrable_finsetSum
  intro j hj
  exact (integrable_const (1 : ℝ)).indicator .of_discrete

private theorem integral_retainedCount {V J : Type*} [Finite V] (p : I)
    (indices : Finset J) (support : J → Finset V) {r : ℕ}
    (hcard : ∀ j ∈ indices, (support j).card = r) :
    (∫ t, retainedCount indices support t ∂setBer(Set.univ, p)) =
      (p : ℝ) ^ r * indices.card := by
  unfold retainedCount
  rw [integral_finsetSum _ (fun _ _ => (integrable_const (1 : ℝ)).indicator .of_discrete)]
  simp only [integral_bernoulli_contains]
  rw [sum_congr rfl (fun j hj => by rw [hcard j hj]), sum_const, nsmul_eq_mul, mul_comm]

private theorem card_walkLength_succ_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : ℕ) (u v : Fin n) :
    (G.finsetWalkLength (i + 1) u v).card ≤ n ^ i := by
  induction i generalizing u with
  | zero =>
    simp only [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    rw [mem_finsetWalkLength_iff] at ha hb
    cases a with
    | nil => simp at ha
    | cons ha' a =>
      cases a with
      | nil =>
        cases b with
        | nil => simp at hb
        | cons hb' b =>
          cases b with
          | nil => rfl
          | cons => simp at hb
      | cons => simp at ha
  | succ i ih =>
    rw [finsetWalkLength, pow_succ]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _w : G.neighborSet u, n ^ i := by
        apply sum_le_sum
        intro w _
        rw [card_map]
        exact ih w
      _ ≤ n ^ i * n := by
        rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
        gcongr
        have hn : Fintype.card (G.neighborSet u) ≤ n := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
            (fun v : G.neighborSet u => v.val) (fun _ _ h => Subtype.ext h)
        exact_mod_cast hn

private abbrev RootedCycle (n i : ℕ) :=
  Σ v : Fin n, {w : (completeGraph (Fin n)).Walk v v // w.length = i ∧ w.IsCycle}

private noncomputable instance (n i : ℕ) (v : Fin n) :
    Fintype {w : (completeGraph (Fin n)).Walk v v // w.length = i ∧ w.IsCycle} := by
  classical
  exact Fintype.ofInjective (fun w => (⟨w.val, w.property.1⟩ :
      {w : (completeGraph (Fin n)).Walk v v // w.length = i}))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

private theorem card_rootedCycle_le (n i : ℕ) :
    Fintype.card (RootedCycle n (i + 1)) ≤ n ^ (i + 1) := by
  classical
  rw [Fintype.card_sigma, pow_succ]
  calc
    _ ≤ ∑ _v : Fin n, n ^ i := by
      apply sum_le_sum
      intro v _
      have hle := Fintype.card_le_of_injective
        (fun (w : {w : (completeGraph (Fin n)).Walk v v // w.length = i + 1 ∧ w.IsCycle}) =>
          (⟨w.val, w.property.1⟩ : {w : (completeGraph (Fin n)).Walk v v // w.length = i + 1}))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
      apply hle.trans
      exact (card_set_walk_length_eq (G := completeGraph (Fin n)) v v (i + 1)).le.trans
        (card_walkLength_succ_le _ i v v)
    _ = _ := by simp [mul_comm]

private noncomputable def cycleEdgeSupport {n i : ℕ} (c : RootedCycle n i) :
    Finset (completeGraph (Fin n)).edgeSet :=
  c.2.val.edges.toFinset.attach.map
    ⟨fun e => ⟨e.val, c.2.val.edges_subset_edgeSet (List.mem_toFinset.mp e.property)⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩

private theorem card_cycleEdgeSupport {n i : ℕ} (c : RootedCycle n i) :
    (cycleEdgeSupport c).card = i := by
  unfold cycleEdgeSupport
  rw [card_map, card_attach, List.toFinset_card_of_nodup c.2.property.2.isTrail.edges_nodup,
    Walk.length_edges, c.2.property.1]

/-- The expected number of rooted, oriented cycles of length `i+1` is
at most `(n*p)^(i+1)`. Counting roots and orientations only increases the count. -/
private theorem integral_rootedCycleCount_le (n i : ℕ) (p : I) :
    (∫ t, retainedCount univ (cycleEdgeSupport (n := n) (i := i + 1)) t
      ∂setBer(Set.univ, p)) ≤ ((n : ℝ) * (p : ℝ)) ^ (i + 1) := by
  rw [integral_retainedCount p _ _ (fun c _ => card_cycleEdgeSupport c), mul_pow,
    card_univ, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_rootedCycle_le n i)
    (pow_nonneg p.property.1 _)

private noncomputable def shortCycleCount (n k : ℕ)
    (t : Set (completeGraph (Fin n)).edgeSet) : ℝ :=
  ∑ i : Fin k, retainedCount univ (cycleEdgeSupport (n := n) (i := i.val + 1)) t

private theorem integral_shortCycleCount_le (n k : ℕ) (p : I)
    (hnp : 1 ≤ (n : ℝ) * p) :
    (∫ t, shortCycleCount n k t ∂setBer(Set.univ, p)) ≤
      k * ((n : ℝ) * (p : ℝ)) ^ k := by
  unfold shortCycleCount
  rw [integral_finsetSum _ (fun _ _ => integrable_retainedCount p _ _)]
  calc
    _ ≤ ∑ i : Fin k, ((n : ℝ) * (p : ℝ)) ^ (i.val + 1) :=
      sum_le_sum fun i _ => integral_rootedCycleCount_le n i.val p
    _ ≤ ∑ _i : Fin k, ((n : ℝ) * (p : ℝ)) ^ k :=
      sum_le_sum fun i _ => pow_le_pow_right₀ hnp i.isLt
    _ = _ := by simp

private theorem measure_shortCycleCount_ge_le (n k : ℕ) (p : I)
    (hnp : 1 ≤ (n : ℝ) * p) {a : ℝ} (ha : 0 < a) :
    setBer(Set.univ, p).real {t | a ≤ shortCycleCount n k t} ≤
      k * ((n : ℝ) * (p : ℝ)) ^ k / a := by
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg (f := shortCycleCount n k)
    ?_ ?_ a).trans (integral_shortCycleCount_le n k p hnp)
  · apply Filter.Eventually.of_forall
    intro t
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro c _
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · unfold shortCycleCount
    exact integrable_finsetSum _ fun _ _ => integrable_retainedCount p _ _

private noncomputable def survivingCycles {n i : ℕ}
    (t : Set (completeGraph (Fin n)).edgeSet) : Finset (RootedCycle n i) := by
  classical
  exact univ.filter (fun c => (cycleEdgeSupport c : Set (completeGraph (Fin n)).edgeSet) ⊆ t)

private noncomputable def shortCycleSupports {n : ℕ} (k : ℕ)
    (t : Set (completeGraph (Fin n)).edgeSet) : Finset (Finset (Fin n)) := by
  classical
  exact (univ : Finset (Fin k)).biUnion
    (fun i => (survivingCycles (i := i.val + 1) t).image (fun c => c.2.val.support.toFinset))

private theorem card_shortCycleSupports_le {n : ℕ} (k : ℕ)
    (t : Set (completeGraph (Fin n)).edgeSet) :
    ((shortCycleSupports k t).card : ℝ) ≤ shortCycleCount n k t := by
  classical
  unfold shortCycleSupports shortCycleCount
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  apply (Nat.cast_le.mpr card_image_le).trans
  unfold survivingCycles retainedCount
  rw [card_filter, Nat.cast_sum]
  exact sum_le_sum fun c _ => by
    by_cases hc : (cycleEdgeSupport c : Set (completeGraph (Fin n)).edgeSet) ⊆ t
    · simp [hc]
    · simp [hc]

private theorem shortCycleSupports_nonempty {n k : ℕ}
    {t : Set (completeGraph (Fin n)).edgeSet} {s : Finset (Fin n)}
    (hs : s ∈ shortCycleSupports k t) : s.Nonempty := by
  classical
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
  obtain ⟨c, _, rfl⟩ := mem_image.mp hi
  exact ⟨c.1, List.mem_toFinset.mpr c.2.val.start_mem_support⟩

private theorem mem_shortCycleSupports_of_isCycle {n k : ℕ}
    {t : Set (completeGraph (Fin n)).edgeSet} {v : Fin n}
    (w : (sampledGraph t).Walk v v) (hc : w.IsCycle) (hk : w.length ≤ k) :
    w.support.toFinset ∈ shortCycleSupports k t := by
  classical
  have hle : sampledGraph t ≤ completeGraph (Fin n) := le_top
  have hlen : 0 < w.length := by have := hc.three_le_length; omega
  let i : Fin k := ⟨w.length - 1, by omega⟩
  let c : RootedCycle n (i.val + 1) :=
    ⟨v, w.mapLe hle, by simpa [i] using (show w.length = w.length - 1 + 1 by omega),
      hc.mapLe hle⟩
  apply mem_biUnion.mpr
  refine ⟨i, mem_univ _, mem_image.mpr ⟨c, ?_, by simp [c]⟩⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro e he
  obtain ⟨e', _, rfl⟩ := mem_map.mp he
  have he' : e'.val ∈ w.edges := by
    have hmem := List.mem_toFinset.mp e'.property
    simpa [c, Walk.edges_mapLe_eq_edges] using hmem
  have hmem := w.edges_subset_edgeSet he'
  rw [sampledGraph, edgeSet_fromEdgeSet] at hmem
  obtain ⟨f, hf, hfe⟩ := hmem.1
  have heq : f = (⟨e'.val, c.2.val.edges_subset_edgeSet (List.mem_toFinset.mp e'.property)⟩ :
      (completeGraph (Fin n)).edgeSet) := Subtype.ext hfe
  change (⟨e'.val, c.2.val.edges_subset_edgeSet (List.mem_toFinset.mp e'.property)⟩ :
    (completeGraph (Fin n)).edgeSet) ∈ t
  rw [← heq]
  exact hf

private theorem exists_sampledGraph_of_bounds (n k r : ℕ) (p : I) (a : ℝ)
    (ha : 0 < a) (hnp : 1 ≤ (n : ℝ) * p) (hsize : (k : ℝ) * r + a ≤ n)
    (hind : (n.choose r : ℝ) * (1 - (p : ℝ)) ^ r.choose 2 < 1 / 2)
    (hcycle : k * ((n : ℝ) * (p : ℝ)) ^ k / a < 1 / 2) :
    ∃ deleted : Finset (Fin n), ∃ G : SimpleGraph {v : Fin n // v ∉ deleted},
      (k : ℕ∞) < G.chromaticNumber ∧ (k : ℕ∞) < G.egirth := by
  classical
  let E := (completeGraph (Fin n)).edgeSet
  let μ := setBer((Set.univ : Set E), p)
  let badInd : Set (Set E) := {t | ∃ s : Finset (Fin n),
    s.card = r ∧ (sampledGraph t).IsIndepSet (s : Set (Fin n))}
  let badCycle : Set (Set E) := {t | a ≤ shortCycleCount n k t}
  have hInd : μ.real badInd < 1 / 2 := by
    apply lt_of_le_of_lt _ hind
    simpa [Measure.real, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (by finiteness) (measure_sampledGraph_independent_set_le (n := n) (r := r) p)
  have hCycle : μ.real badCycle < 1 / 2 :=
    (measure_shortCycleCount_ge_le n k p hnp ha).trans_lt hcycle
  have hgood : ∃ t : Set E, t ∉ badInd ∧ t ∉ badCycle := by
    by_contra! h
    have huniv : badInd ∪ badCycle = Set.univ :=
      Set.eq_univ_of_forall fun t => or_iff_not_imp_left.mpr (h t)
    have hprob := measureReal_union_le (μ := μ) badInd badCycle
    have hone : μ.real Set.univ = 1 := by simp [measureReal_def]
    rw [huniv, hone] at hprob
    linarith
  obtain ⟨t, hti, htc⟩ := hgood
  have hcards : (k : ℝ) * r + (shortCycleSupports k t).card < n := by
    change ¬a ≤ shortCycleCount n k t at htc
    linarith [card_shortCycleSupports_le k t]
  have hIndep (s : Finset (Fin n)) (hs : (sampledGraph t).IsIndepSet (s : Set (Fin n))) :
      s.card ≤ r := by
    by_contra! h
    obtain ⟨u, hu, hcard⟩ := exists_subset_card_eq h.le
    exact hti ⟨u, hcard, hs.mono (coe_subset.mpr hu)⟩
  obtain ⟨deleted, hchi, hgirth⟩ := chromatic_girth_after_deletion (sampledGraph t) k r
    (shortCycleSupports k t) (fun _ => shortCycleSupports_nonempty)
    (fun _ w => mem_shortCycleSupports_of_isCycle w) hIndep (by simpa only [Fintype.card_fin] using
      (show k * r + (shortCycleSupports k t).card < n by exact_mod_cast hcards))
  exact ⟨deleted, (sampledGraph t).induce {v | v ∉ deleted}, hchi, hgirth⟩

open Filter in
private theorem exists_large_parameter (k : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ 2 * (2 * k) ^ k < q ∧
      2 * k * (q : ℝ) ^ (k + 1) * Real.exp (-(q : ℝ) / 4) < 1 / 2 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((k + 1 : ℕ) : ℝ) (1 / 4) (by norm_num)
  have h' := (tendsto_const_nhds (x := (2 * k : ℝ))).mul
    (h.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hrpow (x : ℝ) : x ^ ((k : ℝ) + 1) = x ^ (k + 1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast x (k + 1)
  have ht : Tendsto (fun q : ℕ => 2 * k * (q : ℝ) ^ (k + 1) *
      Real.exp (-(q : ℝ) / 4)) atTop (nhds 0) := by
    simpa [hrpow, mul_assoc, div_eq_mul_inv, mul_comm (4⁻¹ : ℝ)] using h'
  have hsmall := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  exact ((eventually_ge_atTop 2).and ((eventually_gt_atTop (2 * (2 * k) ^ k)).and
    hsmall)).exists

private theorem exists_highGirth_parameters (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n r : ℕ) (p : I) (a : ℝ), 0 < a ∧ 1 ≤ (n : ℝ) * p ∧
      (k : ℝ) * r + a ≤ n ∧
      (n.choose r : ℝ) * (1 - (p : ℝ)) ^ r.choose 2 < 1 / 2 ∧
      k * ((n : ℝ) * (p : ℝ)) ^ k / a < 1 / 2 := by
  obtain ⟨q, hq, hqbig, hsmall⟩ := exists_large_parameter k
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let r := q ^ (k + 1)
  let n := 2 * k * r
  let p : I := ⟨1 / (q : ℝ) ^ k, by positivity,
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))⟩
  let a : ℝ := (n : ℝ) / 2
  have hr : (r : ℝ) = (q : ℝ) ^ (k + 1) := by simp [r]
  have hn : (n : ℝ) = 2 * k * r := by simp [n]
  have ha : 0 < a := by rw [show a = (n : ℝ) / 2 from rfl, hn, hr]; positivity
  have hpr : (p : ℝ) * r = q := by
    rw [hr, pow_succ]
    change 1 / (q : ℝ) ^ k * ((q : ℝ) ^ k * q) = q
    field_simp
  have hnp : (n : ℝ) * (p : ℝ) = 2 * k * q := by
    rw [hn, mul_assoc (2 * (k : ℝ)), mul_comm (r : ℝ), hpr]
  refine ⟨n, r, p, a, ha, ?_, ?_, ?_, ?_⟩
  · rw [hnp]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · dsimp [a]
    linarith
  · have hrpos : 0 < r := by dsimp [r]; positivity
    have hchoose := two_mul_choose_two_succ (r - 1)
    rw [show r - 1 + 1 = r by omega] at hchoose
    have hchoose' : (2 : ℝ) * (r.choose 2 : ℝ) = (r : ℝ) * (r - 1) := by
      have hcast : (2 : ℝ) * (r.choose 2 : ℝ) = r * (r - 1 : ℕ) := by
        exact_mod_cast hchoose
      simpa only [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] using hcast
    have hpexp : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
      linarith [Real.add_one_le_exp (-(p : ℝ))]
    have hquarter : (q : ℝ) / 4 ≤ (p : ℝ) * (r - 1) / 2 := by
      linarith [p.property.2]
    have hneq : (n : ℝ) * Real.exp (-(q : ℝ) / 4) < 1 / 2 := by
      simpa [hn, hr] using hsmall
    calc
      (n.choose r : ℝ) * (1 - (p : ℝ)) ^ r.choose 2
          ≤ (n : ℝ) ^ r * (Real.exp (-(p : ℝ))) ^ r.choose 2 := by
            have hpow := pow_le_pow_left₀ (sub_nonneg.mpr p.property.2) hpexp (r.choose 2)
            apply mul_le_mul _ hpow (pow_nonneg (sub_nonneg.mpr p.property.2) _) (by positivity)
            exact_mod_cast Nat.choose_le_pow n r
      _ = ((n : ℝ) * Real.exp (-((p : ℝ) * (r - 1) / 2))) ^ r := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 2
        linear_combination -((p : ℝ) / 2) * hchoose'
      _ ≤ ((n : ℝ) * Real.exp (-(q : ℝ) / 4)) ^ r := by
        gcongr
        linarith
      _ ≤ (n : ℝ) * Real.exp (-(q : ℝ) / 4) :=
        pow_le_of_le_one (by positivity) (by linarith) hrpos.ne'
      _ < 1 / 2 := hneq
  · apply (div_lt_iff₀ ha).mpr
    rw [hnp, mul_pow, show a = (n : ℝ) / 2 from rfl, hn, hr, pow_succ]
    have hqbig' : (2 : ℝ) * (2 * k) ^ k < q := by exact_mod_cast hqbig
    nlinarith [mul_lt_mul_of_pos_left hqbig' (show 0 < (k : ℝ) * (q : ℝ) ^ k by positivity)]

/-- Theorem 3. For every `k ≥ 2`, a finite graph has both chromatic number
and girth greater than `k`. The construction samples independent edges and
then deletes a vertex from each surviving short-cycle support. -/
theorem theorem_3 (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (k : ℕ∞) < G.chromaticNumber ∧ (k : ℕ∞) < G.egirth := by
  classical
  obtain ⟨n, r, p, a, ha, hnp, hsize, hind, hcycle⟩ := exists_highGirth_parameters k hk
  obtain ⟨deleted, G, hchi, hgirth⟩ :=
    exists_sampledGraph_of_bounds n k r p a ha hnp hsize hind hcycle
  exact ⟨_, inferInstance, G, hchi, hgirth⟩

/-- The random vertex-sampling argument for the crossing lemma. Each edge
has two endpoints, each crossing uses four distinct endpoints, and the
linear drawing bound is assumed for every induced drawing. -/
theorem crossing_bound_of_induced_drawings {V E C : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset E) (crossings : Finset C)
    (ends : E → Finset V) (vertices : C → Finset V)
    (he : ∀ e ∈ edges, (ends e).card = 2)
    (hc : ∀ c ∈ crossings, (vertices c).card = 4)
    (hn : 0 < Fintype.card V) (hm : 4 * Fintype.card V ≤ edges.card)
    (hlinear : ∀ s : Set V,
      0 ≤ retainedCount crossings vertices s - retainedCount edges ends s +
        3 * retainedCount univ (fun v : V => {v}) s) :
    (edges.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ crossings.card := by
  apply crossing_bound_of_sampling (by exact_mod_cast hn) (by exact_mod_cast hm)
  intro p hp hp'
  let q : I := ⟨p, hp, hp'⟩
  let μ := setBer((Set.univ : Set V), q)
  have h := integral_nonneg (μ := μ)
    (f := fun s => retainedCount crossings vertices s - retainedCount edges ends s +
        3 * retainedCount univ (fun v : V => {v}) s) hlinear
  change 0 ≤ ∫ s, (retainedCount crossings vertices - retainedCount edges ends) s +
    3 * retainedCount univ (fun v : V => {v}) s ∂setBer(Set.univ, q) at h
  rw [integral_add ((integrable_retainedCount q crossings vertices).sub
      (integrable_retainedCount q edges ends))
      ((integrable_retainedCount q univ (fun v : V => {v})).const_mul 3)] at h
  simp only [Pi.sub_apply] at h
  rw [
    integral_sub (integrable_retainedCount q crossings vertices)
      (integrable_retainedCount q edges ends), integral_const_mul,
    integral_retainedCount q crossings vertices hc, integral_retainedCount q edges ends he,
    integral_retainedCount q univ (fun v : V => {v}) (r := 1) (by simp)] at h
  simpa [q, mul_assoc] using h

end chapter45

end
