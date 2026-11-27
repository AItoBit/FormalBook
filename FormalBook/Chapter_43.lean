/-
Authors: Matteo Del Vecchio, Aristotle (Harmonic)
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.CategoryTheory.Types.Basic
import FormalBook.Chapter_30

@[expose] public section
/-!
# The chromatic number of Kneser graphs

The general Borsuk–Ulam theorem is represented by an explicit hypothesis
in the topological argument. The Erdős–Ko–Rado bound and the small cases of
the chromatic-number formula are independent of this hypothesis.
-/

noncomputable section

/-- The Borsuk-Ulam theorem in dimension `d` states that for any continuous map from the `d`-sphere
  to `\mathbb{R}^d`, there exists a pair of antipodal points with the same image. -/
def BorsukUlam (d : ℕ) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d),
  ContinuousOn f (Metric.sphere 0 1) →
  ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f x = f (-x)

/-- In dimension zero the codomain has only one point. -/
theorem borsukUlam_zero : BorsukUlam 0 := by
  intro f _
  exact ⟨EuclideanSpace.single 0 1, by simp, Subsingleton.elim _ _⟩

/-- Borsuk–Ulam for the circle follows from the intermediate value theorem
applied to the odd difference of the two antipodal values. -/
theorem borsukUlam_one : BorsukUlam 1 := by
  intro f hf
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS : IsConnected S := isConnected_sphere hrank _ zero_le_one
  obtain ⟨x, hx⟩ := hS.nonempty
  have hneg : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simpa [S, Metric.mem_sphere, dist_zero_right] using hy
  let g (y : EuclideanSpace ℝ (Fin 2)) : ℝ := f y 0 - f (-y) 0
  have hg : ContinuousOn g S := by
    have hf' : ContinuousOn f S := hf
    have hfn : ContinuousOn (fun y => f (-y)) S :=
      hf'.comp continuous_neg.continuousOn hneg
    have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
    exact (hcoord.comp_continuousOn hf').sub (hcoord.comp_continuousOn hfn)
  have hodd (y) : g (-y) = -g y := by simp [g]
  have hz : (0 : ℝ) ∈ g '' S := by
    by_cases h : g x ≤ 0
    · exact hS.isPreconnected.intermediate_value hx (hneg x hx) hg
        ⟨h, by rw [hodd]; linarith⟩
    · exact hS.isPreconnected.intermediate_value (hneg x hx) hx hg
        ⟨by rw [hodd]; linarith, le_of_lt (lt_of_not_ge h)⟩
  obtain ⟨y, hy, hy0⟩ := hz
  refine ⟨y, hy, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact sub_eq_zero.mp hy0

/-- Given a collection of sets `U_i`, there exists a point `x` on the sphere such that the distance
  from `x` to `U_i` is the same as the distance from `-x` to `U_i` for all `i < d`. -/
theorem borsuk_ulam_distances {d : ℕ} (hBU : BorsukUlam d)
    (U : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ∀ i : Fin d,
    Metric.infDist x (U (Fin.castSucc i)) = Metric.infDist (-x) (U (Fin.castSucc i)) := by
  have h_borsuk := hBU
  specialize h_borsuk (fun x => (WithLp.equiv 2 _).symm
  (fun (i : Fin d) => Metric.infDist x (U i.castSucc))) ?_
  · rw[WithLp.equiv_symm_apply]; fun_prop (disch := solve_by_elim);
  · simp only [WithLp.equiv_symm_apply, WithLp.toLp.injEq] at h_borsuk
    exact ⟨h_borsuk.choose, h_borsuk.choose_spec.1, fun i => congr_fun h_borsuk.choose_spec.2 i⟩

/-- If an open set `U` intersected with a symmetric closed set `S` (like a sphere) contains no
  antipodal points, then the closure of that intersection also contains no antipodal points.
  Since we need to apply this to the sphere, which is in particular closed, we may take the closure
  in the ambient space `E`, which is more convenient to formalize.
  Since the open sets of `S` are obtained by intersecting open sets of `E` with `S`, this is indeed
  what is required. -/
lemma closure_inter_sphere_disjoint_neg_of_open_inter_sphere {E : Type*} [NormedAddCommGroup E]
    (U : Set E) (h_open : IsOpen U) (S : Set E)
    (hS_symm : ∀ x ∈ S, -x ∈ S) (h_disjoint : Disjoint (U ∩ S) {x | -x ∈ U ∩ S}) :
    Disjoint (closure (U ∩ S)) {x | -x ∈ U ∩ S} := by
  rw [ Set.disjoint_left ] at *;
  intro x hx h_neg_x_closure;
  obtain ⟨xn, hxn⟩ : ∃ xn : ℕ → E, (∀ n, xn n ∈ U ∩ S) ∧
    Filter.Tendsto xn Filter.atTop (nhds x) := by
    rwa [ mem_closure_iff_seq_limit ] at hx;
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, -xn n ∈ U := by
    have h_neg_xn_in_U : Filter.Tendsto (fun n => -xn n) Filter.atTop (nhds (-x)) := by
      exact hxn.2.neg;
    exact Filter.eventually_atTop.mp ( h_neg_xn_in_U ( h_open.mem_nhds h_neg_x_closure.1 ) );
  exact h_disjoint ( hxn.1 N ) ⟨ hN N le_rfl, hS_symm _ ( hxn.1 N |>.2 ) ⟩

/-- If the `d`-sphere `S^d` is covered by `d+1` sets, i.e.,
  `S^d = U_1 \cup \dots \cup U_d \cup U_{d+1}`, such that each of the first `d` sets
  `U_1, \dots, U_d` is either open or closed, then one of the `d+1` sets contains a pair of
  antipodal points `x^*, -x^*`. Here, we rather take the `U_i` to be open/closed sets of `R^{d+1}`
  whose intersection with `S^d` determines the corresponding open set in the cover. -/
lemma lusternik_schnirelmann {d : ℕ} (hBU : BorsukUlam d)
    (U : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (h_cover : (⋃ i, U i) ⊇ Metric.sphere 0 1)
    (h_open_closed : ∀ i : Fin (d + 1), i ≠ Fin.last d → IsOpen (U i) ∨ IsClosed (U i)) :
    ∃ i, ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, x ∈ U i ∧ -x ∈ U i := by
      obtain ⟨x, hx⟩ : ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∀ i : Fin d,
        Metric.infDist x (U (Fin.castSucc i) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
        = Metric.infDist (-x) (U (Fin.castSucc i) ∩ Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
        convert borsuk_ulam_distances hBU _ using 1;
        convert rfl;
        rotate_right;
        use fun i => U i ∩ Metric.sphere 0 1;
        · rfl;
        · bound;
      obtain ⟨k, hk⟩ : ∃ k : Fin (d + 1),
        x ∈ U k ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
        exact Exists.elim ( Set.mem_iUnion.mp ( h_cover hx.1 ) ) fun i hi => ⟨ i, hi, hx.1 ⟩;
      by_cases hk_last : k = Fin.last d;
      · obtain ⟨l, hl⟩ : ∃ l : Fin (d + 1),
          -x ∈ U l ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
          simp_all +decide [Set.subset_def];
        by_cases hl_last : l = Fin.last d;
        · exact ⟨ k, x, hx.1, hk.1 |> fun h => by aesop, by aesop ⟩;
        · have h_dist_zero : Metric.infDist x
            (U l ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
            have h_dist_zero : Metric.infDist (-x)
              (U l ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
              exact Metric.infDist_zero_of_mem hl;
            cases l using Fin.lastCases <;> aesop;
          have h_closure : x ∈ closure
            (U l ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
            rw [ Metric.mem_closure_iff_infDist_zero ] ; aesop;
            exact ⟨ -x, hl ⟩;
          cases h_open_closed l hl_last <;> simp_all +decide
          · have := closure_inter_sphere_disjoint_neg_of_open_inter_sphere ( U l ) ‹_›
              (Metric.sphere 0 1) (by aesop);
              simp_all +decide [Set.disjoint_left];
            exact not_forall_not.mp fun h => this
              (by intro a a_1 a_2; subst hk_last;
                  simp_all only [not_exists, not_and, not_false_eq_true, implies_true])
              h_closure hl hx.1 |> False.elim;
          · exact ⟨l, x, hx.1,
              by
                rw [closure_eq_iff_isClosed.mpr ( IsClosed.inter ‹_› ( Metric.isClosed_sphere ))]
                  at h_closure;
                aesop⟩;
      · have h_dist_zero :
          Metric.infDist (-x) (U k ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
          have h_dist_zero :
            Metric.infDist x (U k ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
            exact Metric.infDist_zero_of_mem hk;
          cases k using Fin.lastCases <;> aesop;
        have h_neg_x_closure :
          -x ∈ closure (U k ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
          rw [ Metric.mem_closure_iff_infDist_zero ] ; aesop;
          exact ⟨ x, hk ⟩;
        cases h_open_closed k hk_last <;> simp_all +decide only [ne_eq, mem_sphere_iff_norm,
          sub_zero, Set.mem_inter_iff, and_true];
        · have := closure_inter_sphere_disjoint_neg_of_open_inter_sphere ( U k ) ‹_›
            (Metric.sphere 0 1 ) ( by aesop ) ; simp_all +decide only [Set.mem_inter_iff,
              mem_sphere_iff_norm, sub_zero, norm_neg, Set.disjoint_left, Set.mem_ofPred_eq,
              and_true, and_imp, not_and] ;
          contrapose! this
          simp_all only [not_false_eq_true, implies_true, true_and]
          obtain ⟨left, right⟩ := hx
          apply Exists.intro
          · apply And.intro
            · exact h_neg_x_closure
            · simp_all only [neg_neg, norm_neg, and_self];
        · obtain ⟨left, right⟩ := hx
          apply Exists.intro
          · apply Exists.intro
            · apply And.intro
              on_goal 2 => apply And.intro
              on_goal 2 => { exact hk
              }
              · simp_all only
              · apply h_neg_x_closure
                simp_all only [Set.mem_ofPred_eq, Set.inter_subset_left, and_self]


/-- A Kneser graph for natural numbers `n`, `k` is a graph with vertices being `k`-subsets of
  `{1,..,n}` and edges between disjoint sets. -/
def KneserGraph (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel (fun v w => Disjoint v.val w.val)

/-- If `n < 2k`, the Kneser graph has no edges. -/
lemma KneserGraph_no_edges_of_lt_two_mul (n k : ℕ) (h : n < 2 * k) :
    (KneserGraph n k).edgeSet = ∅ := by
      ext ⟨s, hs⟩;
      simp +zetaDelta at *;
      by_contra h_contra
      obtain ⟨A, B, hA, hB, h_disjoint⟩ :
        ∃ A B : Finset (Fin n), A.card = k ∧ B.card = k ∧ Disjoint A B := by
        unfold KneserGraph at h_contra; aesop;
      have := Finset.card_le_univ ( A ∪ B ) ; simp_all +decide [Finset.disjoint_iff_inter_eq_empty]
      grind

/-- The chromatic number of the Kneser graph `K(2k+d, k)` is at most `d+2`. -/
lemma KneserGraph_chromaticNumber_le (n k d : ℕ) (hk : 1 ≤ k) (h : n = 2 * k + d) :
    (KneserGraph n k).chromaticNumber ≤ d + 2 := by
  let color : Finset (Fin n) → Fin (d + 2) := fun A =>
    if hA : ∃ x ∈ A, (x : ℕ) < d + 1 then
      ⟨hA.choose.val, by omega⟩
    else
      ⟨d + 1, by omega⟩
  have hcolor : ∀ (A B : Finset (Fin n)),
      A.card = k → B.card = k → Disjoint A B → color A ≠ color B := by
    intro A B hA_card hB_card hAB
    by_cases hA : ∃ x ∈ A, (x : ℕ) < d + 1 <;>
    by_cases hB : ∃ x ∈ B, (x : ℕ) < d + 1
    · dsimp [color]
      rw [dite_eq_left hA, dite_eq_left hB]
      intro (h_eq : (⟨hA.choose.val, _⟩ : Fin (d + 2)) = ⟨hB.choose.val, _⟩)
      have h_val : hA.choose.val = hB.choose.val := congr_arg (fun (x : Fin (d + 2)) => x.val) h_eq
      have h_fin_eq : hA.choose = hB.choose := Fin.ext h_val
      have hA_in : hA.choose ∈ A := hA.choose_spec.1
      have hB_in : hA.choose ∈ B := by rw [h_fin_eq]; exact hB.choose_spec.1
      exact (Finset.disjoint_left.mp hAB) hA_in hB_in
    · dsimp [color]
      rw [dite_eq_left hA, dite_eq_right hB]
      intro (h_eq : (⟨hA.choose.val, _⟩ : Fin (d + 2)) = ⟨d + 1, _⟩)
      have h_val : hA.choose.val = d + 1 := congr_arg (fun (x : Fin (d + 2)) => x.val) h_eq
      have h_lt : hA.choose.val < d + 1 := hA.choose_spec.2
      omega
    · dsimp [color]
      rw [dite_eq_right hA, dite_eq_left hB]
      intro (h_eq : (⟨d + 1, _⟩ : Fin (d + 2)) = ⟨hB.choose.val, _⟩)
      have h_val : d + 1 = hB.choose.val := congr_arg (fun (x : Fin (d + 2)) => x.val) h_eq
      have h_lt : hB.choose.val < d + 1 := hB.choose_spec.2
      omega
    · dsimp [color]
      have h_union_card : (A ∪ B).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hAB, hA_card, hB_card, two_mul]
      have h_union_subset : A ∪ B ⊆ Finset.univ.filter (fun x : Fin n => d + 1 ≤ (x : ℕ)) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with hxA | hxB
        · contrapose! hA; exact ⟨x, hxA, hA⟩
        · contrapose! hB; exact ⟨x, hxB, hB⟩
      have h_le := Finset.card_le_card h_union_subset
      have h_le_card :
          (Finset.univ.filter (fun x : Fin n => d + 1 ≤ (x : ℕ))).card ≤ n - (d + 1) := by
        rw [← Fintype.card_fin (n - (d + 1))]
        have h_inj : Function.Injective (fun (x : {x : Fin n // d + 1 ≤ (x : ℕ)}) =>
            (⟨x.1.val - (d + 1), by omega⟩ : Fin (n - (d + 1)))) := by
          intro ⟨x, hx_val⟩ ⟨y, hy_val⟩ h_xy
          simp only [Fin.mk.injEq] at h_xy
          have : x.val = y.val := by omega
          exact Subtype.ext (Fin.ext this)
        have h_card_le := Fintype.card_le_of_injective _ h_inj
        rw [Fintype.card_subtype] at h_card_le
        exact h_card_le
      omega
  have h_colorable : (KneserGraph n k).Colorable (d + 2) :=
    ⟨⟨fun v => color v.val, fun {v w} hadj => by
      have h_disj : Disjoint v.val w.val := by
        dsimp [KneserGraph, SimpleGraph.fromRel] at hadj
        tauto
      exact hcolor v.val w.val v.2 w.2 h_disj⟩⟩
  exact h_colorable.chromaticNumber_le

/-- A set of points `S` in `R^d` is in general position if every subset of size at most `d` is
  linearly independent. -/
def GeneralPosition {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ s ⊆ S, s.card ≤ d → LinearIndependent ℝ (fun x : s => (x : EuclideanSpace ℝ (Fin d)))

/-- The moment curve is an explicit construction to obtain points in general position. -/
def momentCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 _).symm (fun (i : Fin d) => t ^ (i : ℕ))

/-- Points on the moment curve are in general position. In particular, there exist a set of points
  in general position. We do this to construct the points explicitly for the proof. -/
lemma momentCurve_general_position {d : ℕ} {s : Finset ℝ} (hs : s.card ≤ d) :
    LinearIndependent ℝ (fun x : s => momentCurve d x) := by
  have h_vandermonde_inv : ∀ (c : Fin s.card → ℝ),
      (∀ j : Fin d, ∑ i : Fin s.card, c i * (s.orderEmbOfFin rfl i) ^ j.val = 0) → c = 0 := by
    intro c hc
    have h_vandermonde_inv : Matrix.mulVec
      (Matrix.of (fun j i : Fin s.card => (s.orderEmbOfFin rfl i) ^ j.val)) c = 0 := by
      ext j; simp_all +decide [ Matrix.mulVec, dotProduct, mul_comm ] ;
      exact hc ⟨ j, by linarith [ Fin.is_lt j ] ⟩;
    have h_vandermonde_inv : Matrix.det
      (Matrix.of (fun j i : Fin s.card => (s.orderEmbOfFin rfl i) ^ j.val)) ≠ 0 := by
      erw [ Matrix.det_transpose, Matrix.det_vandermonde ];
      exact Finset.prod_ne_zero_iff.mpr fun i hi =>
        Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero_of_ne <| by
        simpa [Fin.ext_iff] using ne_of_gt <| Finset.mem_Ioi.mp hj;
    exact Matrix.eq_zero_of_mulVec_eq_zero h_vandermonde_inv ‹_›;
  rw [ Fintype.linearIndependent_iff ];
  intro g hg i
  let e := s.orderIsoOfFin rfl
  have hc : ∀ j : Fin d, ∑ k : Fin s.card, (g (e k)) * (s.orderEmbOfFin rfl k) ^ j.val = 0 := by
    intro j
    have h_eq : ((WithLp.equiv 2 (Fin d → ℝ)) (∑ x : s, g x • momentCurve d x.1)) j = 0 := by
      rw [hg]; rfl
    have h_sum : ((WithLp.equiv 2 (Fin d → ℝ)) (∑ x : s, g x • momentCurve d x.1)) j =
        ∑ x : s, g x * (x.1 ^ j.val) := by
      simp only [WithLp.equiv_apply, WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [Finset.sum_apply]
      simp only [momentCurve, WithLp.equiv_symm_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_sum] at h_eq
    rw [← (s.orderIsoOfFin rfl).sum_comp] at h_eq
    exact h_eq
  have h_c_zero := h_vandermonde_inv (fun k => g (e k)) hc
  have := congr_fun h_c_zero (e.symm i)
  dsimp at this
  rwa [e.apply_symm_apply] at this

/-- The set of points `x` such that the open hemisphere defined by `x` contains some set `A` from
  `V`. In order not to deal with the sphere as a subtype, we extend this definition to the whole
  space using inner products. We will obtain the set we want by only considering sets of points
  on the sphere and then intersecting the obtained set with the sphere.
  In our case, `V` will be an element of the chosen cover of `k`-subsets of `2k + d₀`
  points in general position on the sphere `S^{d₀ + 1}`. -/
@[nolint defsWithUnderscore]
def open_set_for_subsets {d : ℕ} (V : Set (Finset (EuclideanSpace ℝ (Fin d)))) :
  Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∃ A ∈ V, ∀ y ∈ A, inner (𝕜 := ℝ) x y > 0 }

/-- The set of points `x` such that the open hemisphere defined by `x` contains some set `A` from
  `V` is open. -/
lemma is_open_open_set_for_subsets {d : ℕ} (V : Set (Finset (EuclideanSpace ℝ (Fin d)))) :
    IsOpen (open_set_for_subsets V) := by
      convert isOpen_biUnion fun A hA => ?_;
      rotate_left;
      exact Finset ( EuclideanSpace ℝ ( Fin d ) );
      exact V
      exact fun A => { x : EuclideanSpace ℝ ( Fin d ) | ∀ y ∈ A, 0 < inner ℝ x y };
      · simp +decide only [Set.ofPred_forall];
        exact isOpen_biInter_finset fun x hx =>
          isOpen_lt continuous_const <| continuous_id.inner continuous_const;
      · exact Set.ext fun x =>
          ⟨fun hx => by rcases hx with ⟨A, hA, hA'⟩ ; simp; exact ⟨A, hA, hA'⟩,
          fun hx => by rcases Set.mem_iUnion₂.1 hx with ⟨A, hA, hA'⟩ ; exact ⟨ A, hA, hA' ⟩⟩

/-- If `P` is a set of `2k+d` points in general position in `R^{d+2}`, and `C` is the set of points
  `x` such that no `k`-subset of `P` lies in the open hemisphere of `x`, then `C` contains no
  antipodal points. -/
lemma no_antipodal_in_C {k d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin (d + 2))))
    (hP_card : P.card = 2 * k + d) (hP_gp : GeneralPosition P)
    (C : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (hC : C = { x | ∀ A ⊆ P, A.card = k → ∃ y ∈ A, inner (𝕜 := ℝ) x y ≤ 0 }) :
    ∀ x ∈ Metric.sphere 0 1, x ∈ C → -x ∈ C → False := by
      intros x hx_mem hx_C hx_neg_C
      have h_card_Hx : (Finset.filter (fun y => inner ℝ x y > 0) P).card < k := by
        contrapose! hx_C;
        obtain ⟨ A, hA₁, hA₂ ⟩ := Finset.exists_subset_card_eq hx_C;
        exact fun hx =>
          by
            obtain ⟨ y, hy₁, hy₂ ⟩ := hC.subset hx A
              (Finset.Subset.trans hA₁ (Finset.filter_subset _ _ )) hA₂
            linarith [Finset.mem_filter.mp ( hA₁ hy₁ )]
      have h_card_Hnegx : (Finset.filter (fun y => inner ℝ (-x) y > 0) P).card < k := by
        contrapose! hx_neg_C;
        obtain ⟨ A, hA₁, hA₂ ⟩ := Finset.exists_subset_card_eq hx_neg_C;
        grind
      have h_card_Z : (Finset.filter (fun y => inner ℝ x y = 0) P).card ≥ d + 2 := by
        have h_card_Z : (Finset.filter (fun y => inner ℝ x y > 0) P).card +
          (Finset.filter (fun y => inner ℝ x y < 0) P).card +
          (Finset.filter (fun y => inner ℝ x y = 0) P).card = P.card := by
          rw [ Finset.card_filter, Finset.card_filter, Finset.card_filter ];
          rw [ ← Finset.sum_add_distrib, ← Finset.sum_add_distrib ]
          rw [ Finset.card_eq_sum_ones ]
          congr
          ext y
          rcases lt_trichotomy ( inner ℝ x y ) 0 with h | h | h <;> split_ifs <;> linarith;
        simp_all +decide;
        linarith;
      have h_hyperplane : ∃ (s : Subspace ℝ (EuclideanSpace ℝ (Fin (d + 2)))),
        s ≠ ⊤ ∧ ∀ y ∈ Finset.filter (fun y => inner ℝ x y = 0) P, y ∈ s := by
        refine' ⟨LinearMap.ker ( innerₛₗ ℝ x ), _, _⟩ <;> simp_all +decide [Submodule.eq_top_iff'];
        exact ⟨ x, by rw [ real_inner_self_eq_norm_sq ] ; norm_num [ hx_mem ] ⟩;
      obtain ⟨ s, hs_ne_top, hs ⟩ := h_hyperplane;
      have h_dim_s : Module.finrank ℝ s ≤ d + 1 := by
        exact Nat.le_of_lt_succ ( lt_of_le_of_ne ( le_trans ( Submodule.finrank_le _ )
          ( by norm_num ) ) fun con => hs_ne_top <| Submodule.eq_top_of_finrank_eq <| by aesop );
      have h_linear_dep : ∀ (T : Finset (EuclideanSpace ℝ (Fin (d + 2)))),
        T ⊆ Finset.filter (fun y => inner ℝ x y = 0) P → T.card > d + 1 →
        ¬LinearIndependent ℝ (fun y : T => (y : EuclideanSpace ℝ (Fin (d + 2)))) := by
        intros T hT_sub hT_card hT_lin_ind
        have hT_dim : Module.finrank ℝ (Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin (d + 2)))))
          ≤ d + 1 := by
          exact le_trans
            (Submodule.finrank_mono <| Submodule.span_le.mpr <| fun y hy => hs y <| hT_sub hy)
            h_dim_s;
        have hT_dim : Module.finrank ℝ (Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin (d + 2)))))
          = T.card := by
          exact finrank_span_finset_eq_card hT_lin_ind;
        linarith;
      contrapose! h_linear_dep;
      obtain ⟨ T, hT ⟩ := Finset.exists_subset_card_eq h_card_Z;
      exact ⟨ T, hT.1, by linarith, hP_gp T ( Finset.Subset.trans hT.1 ( Finset.filter_subset _ _ ))
        (by linarith) ⟩

/- If `x` and `-x` are both in the open set defined by `V`, then `V` contains two disjoint sets. -/
lemma antipodal_in_open_set_implies_disjoint_sets {d : ℕ}
    (V : Set (Finset (EuclideanSpace ℝ (Fin d)))) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ open_set_for_subsets V) (hnegx : -x ∈ open_set_for_subsets V) :
    ∃ A B, A ∈ V ∧ B ∈ V ∧ Disjoint A B := by
      obtain ⟨ A, hA, hA' ⟩ := hx;
      obtain ⟨ B, hB, hB' ⟩ := hnegx;
      exact ⟨ A, B, hA, hB, Finset.disjoint_left.mpr fun y hy hy' =>
        by have := hA' y hy; have := hB' y hy'; norm_num at *; linarith ⟩

/-- Given a finite set of points `P` of `R^d` in general position, `C` is the set of points
  such that for any `k`-set of `P` we can always find an element `y` such that `x` is not on the
  open hemisphere centered at `y`. In particular, here `C` contains all the points outside the
  sphere as well. -/
@[nolint defsWithUnderscore]
def kneser_C {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
  Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∀ A ⊆ P, A.card = k → ∃ y ∈ A, inner (𝕜 := ℝ) x y ≤ 0 }

/-- The union of the open sets `O_i` and the set `C` covers the entire space. -/
lemma kneser_cover_eq_univ {d k n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (V : Fin n → Set (Finset (EuclideanSpace ℝ (Fin d))))
    (h_partition : (⋃ i, V i) = { A | A ⊆ P ∧ A.card = k }) :
    (⋃ i, open_set_for_subsets (V i)) ∪ kneser_C P k = Set.univ := by
      ext x
      simp [open_set_for_subsets, kneser_C];
      by_cases h : ∃ i : Fin n, ∃ A ∈ V i, ∀ y ∈ A, 0 < ( inner ( 𝕜 := ℝ ) x y ) <;>
        simp_all +decide [ Set.ext_iff ];
      exact Or.inr fun A hA₁ hA₂ =>
        by
            obtain ⟨ i, hi ⟩ := h_partition A |>.2 ⟨ hA₁, hA₂ ⟩
            obtain ⟨ y, hy₁, hy₂ ⟩ := h i A hi
            exact ⟨ y, hy₁, hy₂ ⟩

/-- The set `C` defined for the Kneser graph proof is closed. -/
lemma is_closed_kneser_C {d k : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    IsClosed (kneser_C P k) := by
      set V := { A : Finset (EuclideanSpace ℝ (Fin d)) | A ⊆ P ∧ A.card = k } with hV;
      have hC_eq : kneser_C P k =
        ⋂ A ∈ V, ⋃ y ∈ A, { x : EuclideanSpace ℝ (Fin d) | inner (𝕜 := ℝ) x y ≤ 0 } :=
          by ext; aesop;
      refine' hC_eq ▸ isClosed_biInter fun A hA => _;
      exact Set.Finite.isClosed_biUnion ( Finset.finite_toSet A )
        fun y hy => isClosed_le ( continuous_id.inner continuous_const ) continuous_const

/-- Given a partition of the `k`-subsets of a set of points in general position into `d+1` classes,
  one class contains two disjoint sets. this actually holds on the entire space `R^{d+2}`.-/
theorem kneser_geometric_lemma {k d : ℕ} (hBU : BorsukUlam (d + 1))
    (P : Finset (EuclideanSpace ℝ (Fin (d + 2))))
    (hP_card : P.card = 2 * k + d)
    (hP_gp : GeneralPosition P)
    (V : Fin (d + 1) → Set (Finset (EuclideanSpace ℝ (Fin (d + 2)))))
    (h_partition : (⋃ i, V i) = { A | A ⊆ P ∧ A.card = k }) :
    ∃ i, ∃ A B, A ∈ V i ∧ B ∈ V i ∧ Disjoint A B := by
      have h_cover : (⋃ i, open_set_for_subsets (V i)) ∪ kneser_C P k ⊇ Metric.sphere 0 1 := by
        exact Set.subset_univ _ |> Set.Subset.trans <| kneser_cover_eq_univ P V h_partition |>
          fun h => h.symm ▸ Set.Subset.refl _;
      obtain ⟨j, x, hx⟩ : ∃ j : Fin (d + 2), ∃ x : EuclideanSpace ℝ (Fin (d + 2)),
        x ∈ Metric.sphere 0 1 ∧ x ∈ (if h : j.val < d + 1 then
        open_set_for_subsets (V ⟨j.val, h⟩) else kneser_C P k) ∧
        -x ∈ (if h : j.val < d + 1 then open_set_for_subsets (V ⟨j.val, h⟩) else kneser_C P k) := by
        have h_lusternik_schnirelmann : ∀ (U : Fin (d + 2) → Set (EuclideanSpace ℝ (Fin (d + 2)))),
          (⋃ i, U i) ⊇ Metric.sphere 0 1 → (∀ i : Fin (d + 2), i ≠ Fin.last (d + 1) →
          IsOpen (U i)) → ∃ i : Fin (d + 2), ∃ x : EuclideanSpace ℝ (Fin (d + 2)),
          x ∈ Metric.sphere 0 1 ∧ x ∈ U i ∧ -x ∈ U i := by
          intros U hU hU_open
          apply lusternik_schnirelmann hBU U hU (fun i hi => Or.inl (hU_open i hi));
        specialize h_lusternik_schnirelmann (fun i => if h : i.val < d + 1
          then open_set_for_subsets (V ⟨i.val, h⟩) else kneser_C P k);
        refine' h_lusternik_schnirelmann _ _;
        · intro x hx; specialize h_cover hx; simp_all +decide [ Fin.exists_iff ] ;
          rcases h_cover with ( ⟨ i, hi, hx ⟩ | hx ) <;> [ exact
            ⟨ i, by omega, by simpa [ hi ] using hx ⟩ ;
            exact ⟨ d + 1, Nat.lt_succ_self _, by simpa [ Nat.lt_succ_iff ] using hx ⟩ ];
        · intro i hi; split_ifs <;> simp_all +decide [ Fin.ext_iff ] ;
          · apply_rules [ is_open_open_set_for_subsets ]
          · exact False.elim <| hi <| le_antisymm ( Fin.is_le _ ) ‹_›;
      split_ifs at hx <;> simp_all +decide [ open_set_for_subsets ];
      · obtain ⟨ A, hA₁, hA₂ ⟩ := hx.2.1
        obtain ⟨ B, hB₁, hB₂ ⟩ := hx.2.2
        use ⟨ j, by linarith ⟩, A, hA₁, B, hB₁; rw [ Finset.disjoint_left ]
        intro y hy₁ hy₂
        have := hA₂ y hy₁
        have := hB₂ y hy₂
        linarith;
      · have := no_antipodal_in_C P hP_card hP_gp ( kneser_C P k ) rfl x ( by aesop ) hx.2.1 hx.2.2
        aesop

/-- The geometric Kneser graph on a set of points `P` with parameter `k` has vertices as
  `k`-subsets of `P` and edges between disjoint sets. -/
def GeometricKneserGraph {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    SimpleGraph {s : Finset (EuclideanSpace ℝ (Fin d)) // s ⊆ P ∧ s.card = k} :=
  SimpleGraph.fromRel (fun v w => Disjoint v.val w.val)

/-- The vertices of the geometric Kneser graph on `P` are in bijection with the vertices of the
  standard Kneser graph `K(|P|, k)`. -/
def isoGeometricKneserGraphVertices {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    {s : Finset (EuclideanSpace ℝ (Fin d)) // s ⊆ P ∧ s.card = k} ≃
    {s : Finset (Fin P.card) // s.card = k} := by
  let e := (Equiv.finsetSubtypeComm (· ∈ P)).symm.trans P.equivFin.finsetCongr
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (· ⊆ P) (fun s => s.card = k)).symm.trans
    (e.subtypeEquiv (by intro s; simp [e, Equiv.finsetSubtypeComm]))

/-- The geometric Kneser graph on `P` is isomorphic to the standard Kneser graph `K(|P|, k)`. -/
def isoGeometricKneserGraph {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    GeometricKneserGraph P k ≃g KneserGraph P.card k := by
  refine (show KneserGraph P.card k ≃g GeometricKneserGraph P k from
    { toEquiv := (isoGeometricKneserGraphVertices P k).symm
      map_rel_iff' := ?_ }).symm
  intro v w
  simp only [GeometricKneserGraph, KneserGraph, SimpleGraph.fromRel_adj,
    Equiv.apply_eq_iff_eq, ne_eq, or_self, disjoint_comm]
  change (v ≠ w ∧
    Disjoint ((v.val.map P.equivFin.symm.toEmbedding).map (Function.Embedding.subtype _))
      ((w.val.map P.equivFin.symm.toEmbedding).map (Function.Embedding.subtype _))) ↔ _
  simp only [Finset.disjoint_map]

/- The chromatic number of the geometric Kneser graph on `P` is strictly greater than `d+1`. -/
theorem chromatic_number_geometric_kneser_gt {k d : ℕ} (hBU : BorsukUlam (d + 1)) (hk : 1 ≤ k)
    (P : Finset (EuclideanSpace ℝ (Fin (d + 2))))
    (hP_card : P.card = 2 * k + d)
    (hP_gp : GeneralPosition P) :
    (GeometricKneserGraph P k).chromaticNumber > d + 1 := by
      by_contra h_contra;
      obtain ⟨coloring, hcoloring⟩ : ∃ coloring :
        {s : Finset (EuclideanSpace ℝ (Fin (d + 2))) // s ⊆ P ∧ s.card = k} → Fin (d + 1),
        ∀ v w : {s : Finset (EuclideanSpace ℝ (Fin (d + 2))) // s ⊆ P ∧ s.card = k}, v ≠ w →
        Disjoint v.val w.val → coloring v ≠ coloring w := by
        have h_colorable : (GeometricKneserGraph P k).Colorable (d + 1) := by
          simp +zetaDelta at *;
          exact SimpleGraph.chromaticNumber_le_iff_colorable.mp h_contra;
        obtain ⟨ coloring, hcoloring ⟩ := h_colorable;
        exact ⟨ coloring,
          fun v w hvw hdisj => fun h => hvw <|
            by have := @hcoloring v w; simp_all +decide [ GeometricKneserGraph ] ⟩;
      set V : Fin (d + 1) → Set (Finset (EuclideanSpace ℝ (Fin (d + 2)))) :=
        fun i => {A | ∃ v : {s : Finset (EuclideanSpace ℝ (Fin (d + 2))) // s ⊆ P ∧ s.card = k},
          coloring v = i ∧ v.val = A};
      obtain ⟨i, A, B, hA, hB, h_disjoint⟩ : ∃ i : Fin (d + 1),
        ∃ A B : Finset (EuclideanSpace ℝ (Fin (d + 2))), A ∈ V i ∧ B ∈ V i ∧ Disjoint A B := by
        have := kneser_geometric_lemma hBU P hP_card hP_gp V ?_;
        · exact this;
        · ext A; aesop;
      obtain ⟨ v, hv₁, hv₂ ⟩ := hA;
      obtain ⟨ w, hw₁, hw₂ ⟩ := hB;
      specialize hcoloring v w;
      simp_all +decide [ Finset.disjoint_left ] ;
      exact absurd ( Finset.eq_empty_of_forall_notMem h_disjoint ) ( by aesop )

/-- Isomorphic graphs have the same chromatic number. -/
lemma SimpleGraph.Iso.chromaticNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber := by
      refine' le_antisymm _ _;
      · have h_coloring : ∀ (n : ℕ), H.Colorable n → G.Colorable n := by
          rintro n ⟨ f, hf ⟩;
          use fun v => f (e v);
          exact fun { a b } hab => hf ( e.map_adj_iff.mpr hab );
        exact chromaticNumber_le_of_forall_imp h_coloring;
      · have h_colorable : ∀ k, G.Colorable k → H.Colorable k := by
          intro k hk;
          obtain ⟨ c, hc ⟩ := hk;
          use fun w => c (e.symm w);
          exact fun { a b } hab => hc ( e.symm.map_adj_iff.mpr hab );
        exact chromaticNumber_le_of_forall_imp h_colorable

/-- The set of `n` points on the moment curve in `R^d`. -/
def momentCurvePoints (n d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ : Finset (Fin n)).image (fun (i : Fin n) => momentCurve d (i : ℝ))

/-- The set of points on the moment curve has size `n`, provided `d \geq 2`. -/
lemma momentCurvePoints_card (n d : ℕ) (hd : 2 ≤ d) : (momentCurvePoints n d).card = n := by
  rw [momentCurvePoints, Finset.card_image_of_injective]
  · simp
  · intro i j h
    dsimp at h
    have h_eq : (WithLp.equiv 2 (Fin d → ℝ)) (momentCurve d (i : ℝ)) =
        (WithLp.equiv 2 (Fin d → ℝ)) (momentCurve d (j : ℝ)) := congr_arg _ h
    simp only [momentCurve, WithLp.equiv_symm_apply, WithLp.equiv_apply] at h_eq
    have h1 := congr_fun h_eq ⟨1, by omega⟩
    dsimp at h1
    simp only [pow_one] at h1
    exact Fin.ext (by exact_mod_cast h1)

/-- The points on the moment curve are in general position. -/
lemma momentCurvePoints_generalPosition (n d : ℕ) :
    GeneralPosition (momentCurvePoints n (d + 2)) := by
      intro s hs hcard
      have h_sub :
        ∃ I : Finset ℝ, s = I.image (fun t => momentCurve (d + 2) t) ∧ I.card = s.card := by
        have h_sub : ∃ I : Finset ℝ, s = I.image (fun t => momentCurve (d + 2) t) := by
          use Finset.image (fun x => x) (Finset.filter (fun x => momentCurve (d + 2) x ∈ s)
            (Finset.image (fun i : Fin n => (i : ℝ)) (Finset.univ : Finset (Fin n))));
          ext x; simp [Finset.mem_image];
          constructor <;> intro hx;
          · have := hs hx; unfold momentCurvePoints at this; aesop;
          · grind;
        obtain ⟨ I, rfl ⟩ := h_sub;
        rw [ Finset.card_image_of_injective ];
        · use I;
        · intro t t' h_eq;
          simpa using congr_fun ( WithLp.equiv 2 _ |>.symm.injective h_eq ) ⟨ 1, by linarith ⟩ ;
      obtain ⟨I, hI⟩ := h_sub
      have h_lin_ind : LinearIndependent ℝ (fun t : I => momentCurve (d + 2) t) := by
        convert momentCurve_general_position _;
        linarith;
      rw [ linearIndependent_iff' ] at *;
      intro s_1 g hg i hi
      specialize h_lin_ind (Finset.filter
        (fun x => momentCurve ( d + 2 ) x.1 ∈ s_1.image ( fun x : { x // x ∈ s } => x.val ))
        (Finset.univ : Finset { x // x ∈ I }))
        (fun x => g ⟨ momentCurve ( d + 2 ) x.1, by aesop ⟩ )
      simp_all +decide [ Finset.sum_filter ] ;
      contrapose! h_lin_ind;
      refine' ⟨ _, _ ⟩;
      · convert hg using 1;
        rw [ ← Finset.sum_filter ];
        refine' Finset.sum_bij ( fun x hx => ⟨ momentCurve ( d + 2 ) x, by aesop ⟩ ) _ _ _ _ <;>
          simp +decide [ Finset.mem_filter ];
        · intro a ha x hx hq hx' y hy z hz hq' hy' h
          simp_all +decide;
          simp_all +decide [ momentCurve ];
          replace h := congr_arg ( fun f => f 1 ) h ; aesop;
        · intro a ha ha'
          rw [ hI.1 ] at ha
          rw [ Finset.mem_image ] at ha
          obtain ⟨ t, ht, rfl ⟩ := ha
          use t
          aesop
      · grind

/-- The chromatic number of the Kneser graph `K(2k+d, k)` is exactly `d+2`. -/
theorem KneserGraph_chromaticNumber_eq (n k d : ℕ) (hk : 1 ≤ k) (h : n = 2 * k + d)
    (hBU : BorsukUlam (d + 1)) :
    (KneserGraph n k).chromaticNumber = d + 2 := by
  obtain ⟨P, hP_card, hP_gp⟩ :
      ∃ P : Finset (EuclideanSpace ℝ (Fin (d + 2))), P.card = n ∧ GeneralPosition P := by
    use momentCurvePoints n (d + 2)
    exact ⟨momentCurvePoints_card n (d + 2) (by omega), momentCurvePoints_generalPosition n d⟩
  have h_chromatic_ge : (GeometricKneserGraph P k).chromaticNumber > d + 1 := by
    convert chromatic_number_geometric_kneser_gt hBU hk P ( by linarith ) hP_gp using 1;
  have h_iso_gp : GeometricKneserGraph P k ≃g KneserGraph n k := by
    have h_iso' := isoGeometricKneserGraph P k
    rw [hP_card] at h_iso'
    exact h_iso'
  have h_iso : (KneserGraph n k).chromaticNumber = (GeometricKneserGraph P k).chromaticNumber :=
    (SimpleGraph.Iso.chromaticNumber_eq h_iso_gp).symm
  have h_chromatic_le : (KneserGraph n k).chromaticNumber ≤ d + 2 := by
    convert KneserGraph_chromaticNumber_le n k d hk h using 1;
  refine' le_antisymm h_chromatic_le _;
  refine' h_iso ▸ le_of_not_gt fun h => _;
  contrapose! h_chromatic_ge;
  exact Order.le_of_lt_add_one h

/-! ### The Erdős–Ko–Rado bound and the starting cases -/

open Finset SimpleGraph

/-- The type of `k`-element subsets of `Fin n`. -/
abbrev KneserVertex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The number of vertices of the Kneser graph is the number of `k`-subsets. -/
theorem KneserGraph_card_vertices (n k : ℕ) :
    Fintype.card (KneserVertex n k) = n.choose k := by
  classical
  rw [Fintype.card_subtype]
  have heq : (univ.filter fun s : Finset (Fin n) => s.card = k) = univ.powersetCard k := by
    ext s
    simp
  rw [heq, card_powersetCard, card_univ, Fintype.card_fin]

private theorem kneser_adj_iff {n k : ℕ} (hk : 1 ≤ k) (u v : KneserVertex n k) :
    (KneserGraph n k).Adj u v ↔ Disjoint u.val v.val := by
  rw [KneserGraph, fromRel_adj]
  constructor
  · exact fun h => h.2.elim id (fun hd => hd.symm)
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    have he := (Finset.disjoint_self_iff_empty u.val).mp (heq ▸ h)
    have hcard := u.property
    simp [he] at hcard
    omega

private theorem kneser_indep_iff {n k : ℕ} (hk : 1 ≤ k) (s : Finset (KneserVertex n k)) :
    (KneserGraph n k).IsIndepSet (s : Set (KneserVertex n k)) ↔
      ((s.map (Function.Embedding.subtype _)) : Set (Finset (Fin n))).Intersecting := by
  constructor
  · rintro h _ hu _ hv hd
    obtain ⟨u, hu', heu⟩ := mem_map.mp (mem_coe.mp hu)
    obtain ⟨v, hv', hev⟩ := mem_map.mp (mem_coe.mp hv)
    have hadj := (kneser_adj_iff hk u v).mpr
      (by
        change u.val = _ at heu
        change v.val = _ at hev
        rw [heu, hev]
        exact hd)
    exact h hu' hv' hadj.ne hadj
  · intro h u hu v hv _ hadj
    exact h (mem_coe.mpr (mem_map.mpr ⟨u, hu, rfl⟩))
      (mem_coe.mpr (mem_map.mpr ⟨v, hv, rfl⟩)) ((kneser_adj_iff hk u v).mp hadj)

/-- Erdős–Ko–Rado gives the exact independence number of a Kneser graph. -/
theorem KneserGraph_indepNum_eq {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (KneserGraph n k).indepNum = (n - 1).choose (k - 1) := by
  classical
  have h := chapter30.erdos_ko_rado_isGreatest (X := Fin n) hk
    (by simpa only [Fintype.card_fin] using hn)
  simp only [Fintype.card_fin] at h
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (KneserGraph n k).exists_isNIndepSet_indepNum
    apply h.2
    refine ⟨s.map (Function.Embedding.subtype _), (kneser_indep_iff hk s).mp hs.isIndepSet,
      ?_, by simpa using hs.card_eq⟩
    intro t ht
    obtain ⟨u, _, rfl⟩ := mem_map.mp (mem_coe.mp ht)
    exact u.property
  · obtain ⟨s, hs, hsize, hcard⟩ := h.1
    let e : s ↪ KneserVertex n k :=
      ⟨fun t => ⟨t.val, hsize t.property⟩, fun u v he => Subtype.ext (Subtype.mk.inj he)⟩
    let t := s.attach.map e
    have ht : t.map (Function.Embedding.subtype _) = s := by
      ext A
      simp only [t, Finset.map_map, mem_map, Function.Embedding.trans_apply, mem_attach, true_and]
      exact ⟨by rintro ⟨u, rfl⟩; exact u.property,
        fun hA => ⟨⟨A, hA⟩, rfl⟩⟩
    have hind := (kneser_indep_iff hk t).mpr (ht ▸ hs)
    simpa [t, hcard] using hind.card_le_indepNum

/-- Counting color-class sizes yields the book's bound `n ≤ k * m` for an
`m`-coloring, the integer form of `χ(K(n,k)) ≥ n/k`. -/
theorem KneserGraph_le_mul_of_colorable {n k m : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hc : (KneserGraph n k).Colorable m) :
    n ≤ k * m := by
  classical
  obtain ⟨c⟩ := hc
  let a := (n - 1).choose (k - 1)
  have hfiber (i : Fin m) (_ : i ∈ univ) :
      ((univ : Finset (KneserVertex n k)).filter (fun v => c v = i)).card ≤ a := by
    let s := (univ : Finset (KneserVertex n k)).filter (fun v => c v = i)
    have h : (KneserGraph n k).IsIndepSet (s : Set (KneserVertex n k)) := by
      intro u hu v hv _ hadj
      exact c.valid hadj ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    have hle := h.card_le_indepNum
    rw [KneserGraph_indepNum_eq hk hn] at hle
    exact hle
  have hcard : n.choose k ≤ a * m := by
    simpa only [card_univ, KneserGraph_card_vertices, Fintype.card_fin] using
      card_le_mul_card_image_of_maps_to (f := fun u => c u) (s := univ) (t := univ)
        (by simp) a hfiber
  have ha : 0 < a := Nat.choose_pos (by omega)
  have hidentity : n * a = n.choose k * k := by
    simpa only [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] using
      Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have hmul : n * a ≤ (k * m) * a := by
    rw [hidentity]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_right k hcard
  exact Nat.le_of_mul_le_mul_right hmul ha

/-- The chromatic-number formula in the starting cases highlighted by the book. -/
theorem KneserGraph_chromaticNumber_eq_small (n k d : ℕ) (hk : 1 ≤ k)
    (h : n = 2 * k + d) (hsmall : k = 1 ∨ d ≤ 1) :
    (KneserGraph n k).chromaticNumber = d + 2 := by
  apply le_antisymm (KneserGraph_chromaticNumber_le n k d hk h)
  refine le_of_not_gt fun hlt => ?_
  have hcolor : (KneserGraph n k).Colorable (d + 1) :=
    chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt)
  have hcount := KneserGraph_le_mul_of_colorable hk (by omega) hcolor
  rcases hsmall with rfl | hd
  · simp at hcount
    omega
  · interval_cases d <;> simp at hcount <;> omega

/-- The chapter's auxiliary assertion of Gale, for spheres of positive
dimension. Every open hemisphere contains at least `k` points of the set. -/
def GaleHemisphereStatement (d k : ℕ) : Prop :=
  0 < d → ∃ P : Finset (EuclideanSpace ℝ (Fin (d + 1))),
    P.card = 2 * k + d ∧
    (P : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Metric.sphere 0 1 ∧
    ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ∈ Metric.sphere 0 1 →
      k ≤ (P.filter (fun y => 0 < inner ℝ x y)).card

/-- In the balanced case, the only neighbor of a vertex is its complement. -/
theorem KneserGraph_balanced_adj_iff {k : ℕ} (hk : 1 ≤ k)
    (u v : KneserVertex (2 * k) k) :
    (KneserGraph (2 * k) k).Adj u v ↔ v.val = u.valᶜ := by
  rw [kneser_adj_iff hk]
  constructor
  · intro hd
    have hsub : v.val ⊆ u.valᶜ := by
      intro x hx
      exact mem_compl.mpr fun hu => Finset.disjoint_left.mp hd hu hx
    apply eq_of_subset_of_card_le hsub
    rw [card_compl, Fintype.card_fin, u.property, v.property]
    omega
  · intro h
    rw [h]
    exact disjoint_compl_right

/-- The Petersen graph in its outer pentagon, inner star, and spoke presentation.
The first coordinate selects the inner star when it is true. -/
def PetersenGraph : SimpleGraph (Bool × Fin 5) :=
  fromRel fun u v => if u.1 = v.1 then
    v.2 = u.2 + (if u.1 then 2 else 1) ∨ u.2 = v.2 + (if u.1 then 2 else 1)
    else u.2 = v.2

private def petersenPair (v : Bool × Fin 5) : Finset (Fin 5) :=
  if v.1 then {2 * v.2 + 2, 2 * v.2 + 4} else {2 * v.2, 2 * v.2 + 1}

private def petersenVertex (v : Bool × Fin 5) : KneserVertex 5 2 :=
  ⟨petersenPair v, (show ∀ w : Bool × Fin 5, (petersenPair w).card = 2 by decide) v⟩

/-- The set-pair model and the pentagon-and-star model of the Petersen graph agree. -/
theorem petersenIsoKneser : Nonempty (PetersenGraph ≃g KneserGraph 5 2) := by
  have h : ∀ u v : Bool × Fin 5,
      (KneserGraph 5 2).Adj (petersenVertex u) (petersenVertex v) ↔
        PetersenGraph.Adj u v := by
    unfold KneserGraph PetersenGraph
    decide
  exact ⟨{ toEquiv := Equiv.ofBijective petersenVertex (by decide)
           map_rel_iff' := h _ _ }⟩

/-- For one point per hemisphere, the coordinate unit vectors and the
normalized negative diagonal give a Gale configuration. -/
theorem galeHemisphere_one (d : ℕ) : GaleHemisphereStatement d 1 := by
  classical
  intro _
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e (i : Fin (d + 1)) : E := EuclideanSpace.single i 1
  let z : E := WithLp.toLp 2 (fun _ => -1)
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (fun w : E => w 0) h
    norm_num [z] at he
  let w : E := ‖z‖⁻¹ • z
  let P := insert w (univ.image e)
  have hwin : w ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have heinj : Function.Injective e := by
    intro i j h
    by_contra hne
    have hi := congrArg (fun v : E => v i) h
    simp [e, (show i ≠ j from hne)] at hi
  have hwout : w ∉ univ.image e := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have hh := congrArg (fun v : E => v i) hi
    have hpos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
    simp only [e, PiLp.single_apply] at hh
    change (1 : ℝ) = ‖z‖⁻¹ * (-1) at hh
    linarith
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hwout, card_image_of_injective _ heinj, card_univ, Fintype.card_fin]
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hwin
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simp [e]
  · intro x hx
    apply card_pos.mpr
    by_cases h : ∃ i : Fin (d + 1), 0 < x i
    · obtain ⟨i, hi⟩ := h
      refine ⟨e i, mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩), ?_⟩⟩
      simpa [e, EuclideanSpace.inner_single_right] using hi
    · push Not at h
      have hxne : x ≠ 0 := by
        intro heq
        simp [heq] at hx
      have hlt : ∃ i : Fin (d + 1), x i < 0 := by
        by_contra! hn
        apply hxne
        ext i
        exact le_antisymm (h i) (hn i)
      obtain ⟨i, hi⟩ := hlt
      have hsum : ∑ j : Fin (d + 1), x j < 0 := by
        rw [← sum_erase_add _ _ (mem_univ i)]
        have hrest : ∑ j ∈ (univ : Finset (Fin (d + 1))).erase i, x j ≤ 0 :=
          sum_nonpos fun j _ => h j
        linarith
      have hzinner : 0 < inner ℝ x z := by
        simpa [PiLp.inner_apply, z, sum_neg_distrib] using neg_pos.mpr hsum
      exact ⟨w, mem_filter.mpr ⟨mem_insert_self _ _, by
        rw [inner_smul_right]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hz)) hzinner⟩⟩
