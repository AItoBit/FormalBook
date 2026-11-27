/-
Copyright 2022 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
-/
module

public import Archive.Wiedijk100Theorems.FriendshipGraphs
public import Mathlib.Data.Fintype.Defs
import FormalBook.Ch44.Auxiliary
import Mathlib.Data.Nat.Pairing
import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
/-!
# Of friends and politicians — The Friendship Theorem via ℝ eigenvalue analysis

## Proof outline (following "Proofs from THE BOOK", Chapter 44)

The proof proceeds in two steps:

**(1) Combinatorial step:** If no vertex is adjacent to all others, then the graph must be
*k*-regular for some `k`, with `n = k² - k + 1` vertices. (This part is imported from
`Archive.Wiedijk100Theorems.FriendshipGraphs`.)

**(2) Linear algebra step (the contradiction for k ≥ 3):**
We analyze the eigenvalues of the adjacency matrix `A` using the relation `A² = (k-1)I + J`,
where `J` is the all-ones matrix.

Following the book's approach:
- **J's eigenvalues:** The all-ones matrix `J` has eigenvalue `n` (multiplicity 1, eigenvector
  the all-ones vector) and eigenvalue `0` (multiplicity `n-1`, on the orthogonal complement).
- **A²'s eigenvalues:** Since `A² = (k-1)I + J`, the eigenvalues of `A²` are
  `k-1+n = k²` (multiplicity 1) and `k-1` (multiplicity `n-1`).
- **A's eigenvalues:** Since `A` is symmetric (hence diagonalizable), the eigenvalues of `A`
  are `k` (multiplicity 1) and `±√(k-1)` (multiplicities `r` and `s`, with `r+s = n-1`).
- **Trace argument:** `tr(A) = 0` gives `k + r√(k-1) - s√(k-1) = 0`, so
  `√(k-1) = k/(s-r)` is rational.

**Dedekind's lemma (1858)** then forces `√(k-1)` to be an integer `h`, giving
`k = h² + 1` and `h | h² + 1`, hence `h | 1`, so `k = 2` — contradiction.

### Dedekind's lemma: book proof and formalization

The book presents Dedekind's 1858 proof by *infinite descent*: let `n₀` be the smallest
natural number with `n₀√m ∈ ℕ`. If `√m ∉ ℕ`, pick `ℓ ∈ ℕ` with `0 < √m - ℓ < 1`, then
`n₁ := n₀(√m - ℓ) < n₀` also satisfies `n₁√m ∈ ℕ`, contradicting minimality.

Our primary formalization follows this infinite descent directly: given `p² = m·q²`, if
`q ∤ p` we construct a smaller witness `q₁ = p mod q` with `p₁² = m·q₁²` where
`p₁ = m·q - ⌊p/q⌋·p`. This is the "smallest denominator" argument in pure arithmetic.

An alternative proof using coprime fractions is also provided.
-/

set_option maxHeartbeats 6400000

namespace chapter44

open scoped Classical
open Finset SimpleGraph Theorems100 Matrix

variable {V : Type*} [Fintype V] [Nonempty V]
variable {G : SimpleGraph V} {d : ℕ}

/-! ### Main contradiction: a k-regular friendship graph with k ≥ 3 cannot exist

The proof follows the book's eigenvalue analysis:

**Step 1.** `A² = (k-1)I + J` (from the friendship + regularity conditions).

**Step 2. J's eigenvalues.** `J` has eigenvalue `n` (multiplicity 1) and `0` (multiplicity `n-1`).
The all-ones vector `𝟏` is an eigenvector for eigenvalue `n`, and any vector orthogonal to `𝟏`
is in the kernel of `J`.

**Step 3. A²'s eigenvalues.** From `A² = (k-1)I + J`:
- Eigenvalue `k-1+n = k²` with multiplicity 1 (on `span{𝟏}`)
- Eigenvalue `k-1` with multiplicity `n-1` (on `𝟏⊥`)

**Step 4. A's eigenvalues.** Since `A` is real symmetric, it is diagonalizable. Its eigenvalues
must square to eigenvalues of `A²`, so they are `±k` and `±√(k-1)`. The all-ones vector gives
eigenvalue `+k` (multiplicity 1). The remaining `n-1` eigenvalues are `±√(k-1)`.

**Step 5. Trace.** `tr(A) = 0` gives `k + r√(k-1) - s√(k-1) = 0`, making `√(k-1)` rational.
Dedekind's lemma forces `√(k-1) ∈ ℤ`, leading to `k = 2` — contradiction.

In the formalization, Steps 2–4 are captured via the annihilating polynomial
`(A² - (k-1)I)(A² - k²I) = 0`, which is equivalent to analyzing J's eigenvalues and lifting
through `A² = (k-1)I + J`. The polynomial factors correspond exactly to the two eigenspaces
of J (the `𝟏`-direction and its complement). -/

theorem false_of_three_le_degree_real (hG : Friendship G) (hd : G.IsRegularOfDegree d)
    (h3 : 3 ≤ d) : False := by
  classical
  -- A is symmetric (the adjacency matrix of an undirected graph)
  have hAH : (G.adjMatrix ℝ).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, adjMatrix_apply, G.adj_comm j i]
  let ev := hAH.eigenvalues
  let eb := hAH.eigenvectorBasis
  let n := Fintype.card V
  let J : Matrix V V ℝ := of fun (_ _ : V) => (1 : ℝ)
  -- ── Combinatorial setup from part (1) ──
  have hcard : d + (n - 1) = d * d := Friendship.card_of_regular hG hd
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_eq : (n : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) + 1 := by
    have : n + d = d * d + 1 := by omega
    have : (↑n + ↑d : ℝ) = ↑d * ↑d + 1 := by exact_mod_cast this
    nlinarith
  -- ── Step 1: A² = (k-1)I + J ──
  have hAsq : (G.adjMatrix ℝ) ^ 2 = ((d : ℝ) - 1) • (1 : Matrix V V ℝ) + J := by
    have h := Friendship.adjMatrix_sq_of_regular (R := ℝ) hG hd
    ext i j
    have : ((G.adjMatrix ℝ) ^ 2) i j = if i = j then (d : ℝ) else 1 := by
      rw [h]; simp [of_apply]
    simp only [this, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply, of_apply, J]
    split_ifs <;> ring
  -- ── Step 2: J² = n·J (J has eigenvalue n on 𝟏, eigenvalue 0 on 𝟏⊥) ──
  have hJsq : J * J = (n : ℝ) • J := by
    show J * J = (Fintype.card V : ℝ) • J
    ext i j; simp [J, mul_apply, of_apply, sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.smul_apply,
      smul_eq_mul]
  -- ── Step 4 (trace): ∑ eigenvalues = tr(A) = 0 ──
  have hsum0 : ∑ i : V, ev i = 0 := by
    have h1 := hAH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h1
    rw [trace_adjMatrix ℝ G] at h1; linarith
  -- ── Steps 2–3 via annihilating polynomial: (A²-(k-1)I)(A²-k²I) = 0 ──
  have hpoly : ((G.adjMatrix ℝ) ^ 2 - ((d : ℝ) - 1) • 1) *
      ((G.adjMatrix ℝ) ^ 2 - (d : ℝ) ^ 2 • 1) = 0 := by
    have hJ : (G.adjMatrix ℝ) ^ 2 - ((d : ℝ) - 1) • 1 = J := by rw [hAsq]; abel
    have hJn : (G.adjMatrix ℝ) ^ 2 - (d : ℝ) ^ 2 • 1 = J - (n : ℝ) • 1 := by
      rw [hAsq, hn_eq]; ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.add_apply, of_apply, J]
      split_ifs <;> ring
    rw [hJ, hJn, mul_sub, mul_smul_comm, hJsq, mul_one, sub_self]
  -- ── Step 3: each eigenvalue λ satisfies λ² ∈ {k-1, k²} ──
  have hev_sq : ∀ j : V, ev j ^ 2 = (d : ℝ) - 1 ∨ ev j ^ 2 = (d : ℝ) ^ 2 := by
    intro j
    have hv := hAH.mulVec_eigenvectorBasis j
    set v := (eb j).ofLp
    have hA2v : (G.adjMatrix ℝ) ^ 2 *ᵥ v = ev j ^ 2 • v := by
      show _ = hAH.eigenvalues j ^ 2 • v
      rw [sq (G.adjMatrix ℝ), ← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, sq]
    have h1 : ((G.adjMatrix ℝ) ^ 2 - ((d : ℝ) - 1) • 1) *ᵥ v =
        (ev j ^ 2 - ((d : ℝ) - 1)) • v := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, hA2v, sub_smul]
    have h2 : ((G.adjMatrix ℝ) ^ 2 - (d : ℝ) ^ 2 • 1) *ᵥ v =
        (ev j ^ 2 - (d : ℝ) ^ 2) • v := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, hA2v, sub_smul]
    have h3 : ((ev j ^ 2 - ((d : ℝ) - 1)) * (ev j ^ 2 - (d : ℝ) ^ 2)) • v = 0 := by
      calc ((ev j ^ 2 - ((d : ℝ) - 1)) * (ev j ^ 2 - (d : ℝ) ^ 2)) • v
          = ((G.adjMatrix ℝ) ^ 2 - ((d : ℝ) - 1) • 1) *ᵥ
            ((ev j ^ 2 - (d : ℝ) ^ 2) • v) := by
            rw [mulVec_smul, h1, smul_smul]; ring_nf
        _ = ((G.adjMatrix ℝ) ^ 2 - ((d : ℝ) - 1) • 1) *ᵥ
            (((G.adjMatrix ℝ) ^ 2 - (d : ℝ) ^ 2 • 1) *ᵥ v) := by rw [h2]
        _ = (((G.adjMatrix ℝ) ^ 2 - ((d : ℝ) - 1) • 1) *
            ((G.adjMatrix ℝ) ^ 2 - (d : ℝ) ^ 2 • 1)) *ᵥ v := mulVec_mulVec ..
        _ = 0 := by rw [hpoly, zero_mulVec]
    have hv_ne : v ≠ 0 := by
      intro habs
      exact absurd (eb.orthonormal.1 j) (by
        have : (eb j : EuclideanSpace ℝ V) = 0 := by ext i; exact congr_fun habs i
        simp [this])
    rcases mul_eq_zero.mp (smul_eq_zero.mp h3 |>.resolve_right hv_ne) with h | h
    · left; linarith
    · right; linarith
  -- ── ∑ ev² = n·d (from tr(A²)) ──
  have hsum_sq : ∑ j : V, ev j ^ 2 = (n : ℝ) * (d : ℝ) := by
    have htr : ∑ j : V, ev j ^ 2 = ((G.adjMatrix ℝ) ^ 2).trace := by
      show ∑ j, hAH.eigenvalues j ^ 2 = _
      conv_rhs => rw [hAH.spectral_theorem]
      rw [← map_pow, trace_unitary_conj]
      simp [trace_diagonal, sq, diagonal_mul_diagonal]
    have htrval : ((G.adjMatrix ℝ) ^ 2).trace = (n : ℝ) * d := by
      rw [hAsq]
      simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
        of_apply, J]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast; ring
    linarith
  -- ── Step 4–5: Partition eigenvalues into "big" (λ²=k²) and "small" (λ²=k-1) ──
  let big := Finset.univ.filter (fun j : V => ev j ^ 2 = (d : ℝ) ^ 2)
  let small := Finset.univ.filter (fun j : V => ev j ^ 2 = (d : ℝ) - 1)
  have hpart : big ∪ small = Finset.univ := by
    ext j; constructor
    · intro _; exact Finset.mem_univ _
    · intro _
      simp only [big, small, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hev_sq j).symm
  have hdisj : Disjoint big small := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; nlinarith
  have hcard_sum : big.card + small.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ]
  -- |big| = 1
  have hbig1 : big.card = 1 := by
    have hbs : ∑ j ∈ big, ev j ^ 2 + ∑ j ∈ small, ev j ^ 2 = (n : ℝ) * d := by
      rw [← Finset.sum_union hdisj, hpart]; exact hsum_sq
    have hbig_s : ∀ j ∈ big, ev j ^ 2 = (d : ℝ) ^ 2 := fun j hj => by
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
    have hsmall_s : ∀ j ∈ small, ev j ^ 2 = ((d : ℝ) - 1) := fun j hj => by
      simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
    rw [Finset.sum_congr rfl hbig_s, Finset.sum_congr rfl hsmall_s,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hbs
    have h2 : (big.card : ℝ) + (small.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_sum
    have hmul : (big.card : ℝ) * ((d : ℝ) ^ 2 - (d : ℝ) + 1) = (n : ℝ) := by nlinarith
    rw [hn_eq] at hmul
    have hpos : (0 : ℝ) < (d : ℝ) ^ 2 - (d : ℝ) + 1 := by nlinarith
    have : (big.card : ℝ) = 1 := by
      nlinarith [mul_comm (big.card : ℝ) ((d : ℝ) ^ 2 - (d : ℝ) + 1)]
    exact_mod_cast this
  -- ── Step 5: Trace equation → √(k-1) is rational ──
  have hsmall_ev_sq : (∑ j ∈ small, ev j) ^ 2 = (d : ℝ) ^ 2 := by
    have hev_split : ∑ j ∈ big, ev j + ∑ j ∈ small, ev j = 0 := by
      rw [← Finset.sum_union hdisj, hpart]; exact hsum0
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hbig1
    have hbig_sq : (∑ j ∈ big, ev j) ^ 2 = (d : ℝ) ^ 2 := by
      rw [hj₀, Finset.sum_singleton]
      have : j₀ ∈ big := by rw [hj₀]; exact Finset.mem_singleton_self _
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have : ∑ j ∈ small, ev j = -(∑ j ∈ big, ev j) := by linarith
    rw [this, neg_sq]; exact hbig_sq
  have hsmall_ev : ∀ j ∈ small, ev j ^ 2 = ((d - 1 : ℕ) : ℝ) := by
    intro j hj; simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [this]; exact hj
  -- ── Apply Dedekind's lemma to reach contradiction ──
  rcases Nat.eq_zero_or_pos (d - 1) with hd0 | hd1
  · omega
  · obtain ⟨k, hk_eq⟩ := sq_sum_eq_sq_mul small ev (d - 1) hd1 hsmall_ev
    have hdk : (d - 1 : ℕ) * k ^ 2 = d ^ 2 := by
      have : ((d - 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 = (d : ℝ) ^ 2 := by
        rw [← hk_eq]; exact hsmall_ev_sq
      have h1 : ((d - 1 : ℕ) * k ^ 2 : ℕ) = (d ^ 2 : ℕ) := by exact_mod_cast this
      exact h1
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · simp at hdk; nlinarith
      · exact hkp
    exact false_of_sq_mul_pred_eq_sq d k h3 hk_pos (by linarith)

theorem friendship_theorem
    (h : ∀ ⦃v w : V⦄, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1) :
    ∃ v : V, ∀ w : V, v ≠ w → G.Adj v w := by
  have hG : Friendship G := h
  by_contra npG
  rcases hG.isRegularOf_not_existsPolitician npG with ⟨d, dreg⟩
  rcases lt_or_ge d 3 with hlt | hge
  · exact npG (hG.existsPolitician_of_degree_le_two dreg (Nat.lt_succ_iff.mp hlt))
  · exact false_of_three_le_degree_real hG dreg hge

/-- Every pair of distinct vertices has a unique common neighbor. This formulation
also applies when the vertex type is infinite. -/
def UniqueCommonNeighbors {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ ⦃u v : W⦄, u ≠ v → ∃! w, H.Adj u w ∧ H.Adj v w

theorem uniqueCommonNeighbors_iff_friendship {W : Type*} [Fintype W]
    (H : SimpleGraph W) : UniqueCommonNeighbors H ↔ Friendship H := by
  classical
  have hcard (u v : W) :
      (∃! w, w ∈ H.commonNeighbors u v) ↔ Fintype.card (H.commonNeighbors u v) = 1 := by
    rw [Fintype.existsUnique_iff_card_one, Fintype.card_subtype]
  exact ⟨fun h u v huv => (hcard u v).mp (h huv),
    fun h u v huv => (hcard u v).mpr (h huv)⟩

/-! ### Classification of finite friendship graphs -/

/-- A windmill consists of a hub joined to every other vertex, with a perfect
matching on the remaining vertices. The single vertex is the zero-blade case. -/
def IsWindmill {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ hub : W, (∀ v, v ≠ hub → H.Adj hub v) ∧
    ∀ v, v ≠ hub → ∃! w, w ≠ hub ∧ H.Adj v w

theorem IsWindmill.uniqueCommonNeighbors {W : Type*} {H : SimpleGraph W}
    (h : IsWindmill H) : UniqueCommonNeighbors H := by
  obtain ⟨hub, hh, hm⟩ := h
  intro u v huv
  by_cases hu : u = hub
  · subst u
    obtain ⟨w, ⟨hw, hvw⟩, huniq⟩ := hm v huv.symm
    exact ⟨w, ⟨hh w hw, hvw⟩, fun y hy => huniq y ⟨hy.1.ne.symm, hy.2⟩⟩
  by_cases hv : v = hub
  · subst v
    obtain ⟨w, ⟨hw, huw⟩, huniq⟩ := hm u hu
    exact ⟨w, ⟨huw, hh w hw⟩, fun y hy => huniq y ⟨hy.2.ne.symm, hy.1⟩⟩
  refine ⟨hub, ⟨(hh u hu).symm, (hh v hv).symm⟩, fun w hw => ?_⟩
  by_contra hne
  obtain ⟨y, _, hy⟩ := hm w hne
  exact huv ((hy u ⟨hu, hw.1.symm⟩).trans (hy v ⟨hv, hw.2.symm⟩).symm)

/-- The finite nonempty friendship graphs are precisely the windmills. -/
theorem friendship_iff_isWindmill : Friendship G ↔ IsWindmill G := by
  constructor
  · intro h
    obtain ⟨hub, hh⟩ := friendship_theorem h
    refine ⟨hub, fun v hv => hh v hv.symm, fun v hv => ?_⟩
    obtain ⟨w, ⟨hhw, hvw⟩, huniq⟩ :=
      (uniqueCommonNeighbors_iff_friendship G).mpr h hv.symm
    exact ⟨w, ⟨hhw.ne.symm, hvw⟩, fun y hy => huniq y ⟨hh y hy.1.symm, hy.2⟩⟩
  · exact fun h => (uniqueCommonNeighbors_iff_friendship G).mp h.uniqueCommonNeighbors

/-! ### Paths and Kotzig's conjecture -/

/-- Every pair of distinct vertices is joined by a unique simple path of
exactly the given length. Paths are oriented from the first endpoint to the second. -/
def UniquePathsOfLength {W : Type*} (H : SimpleGraph W) (length : ℕ) : Prop :=
  ∀ ⦃u v : W⦄, u ≠ v → ∃! p : H.Walk u v, p.IsPath ∧ p.length = length

private theorem isPath_of_length_two {W : Type*} {H : SimpleGraph W} {u v : W}
    (huv : u ≠ v) (p : H.Walk u v) (h : p.length = 2) : p.IsPath := by
  match p with
  | .cons ha (.cons hb .nil) =>
    simp [Walk.isPath_def, ha.ne, hb.ne, huv]
  | .nil => simp at h
  | .cons _ .nil => simp at h
  | .cons _ (.cons _ (.cons _ _)) => simp at h

theorem uniquePathsOfLength_two_iff {W : Type*} (H : SimpleGraph W) :
    UniquePathsOfLength H 2 ↔ UniqueCommonNeighbors H := by
  classical
  constructor
  · intro h u v huv
    obtain ⟨p, ⟨_, hp⟩, huniq⟩ := h huv
    let e := H.walkLengthTwoEquivCommonNeighbors u v
    let w := e ⟨p, hp⟩
    refine ⟨w, w.property, fun z hz => ?_⟩
    let q := e.symm ⟨z, hz⟩
    have hq : q = ⟨p, hp⟩ := Subtype.ext
      (huniq q.val ⟨isPath_of_length_two huv q.val q.property, q.property⟩)
    exact congrArg Subtype.val (show (⟨z, hz⟩ : H.commonNeighbors u v) = w by
      simpa [q, w] using congrArg e hq)
  · intro h u v huv
    obtain ⟨w, hw, huniq⟩ := h huv
    let e := H.walkLengthTwoEquivCommonNeighbors u v
    let p := e.symm ⟨w, hw⟩
    refine ⟨p.val, ⟨isPath_of_length_two huv p.val p.property, p.property⟩, ?_⟩
    rintro q ⟨_, hq⟩
    let z := e ⟨q, hq⟩
    have hz : z = ⟨w, hw⟩ := Subtype.ext (huniq z z.property)
    exact congrArg Subtype.val (show (⟨q, hq⟩ : {p : H.Walk u v // p.length = 2}) = p by
      simpa [z, p] using congrArg e.symm hz)

/-- Kotzig's conjecture, stated on finite graphs with at least two vertices
to rule out the vacuous cases. -/
def KotzigConjecture : Prop :=
  ∀ (n length : ℕ), 2 ≤ n → 3 ≤ length →
    ∀ H : SimpleGraph (Fin n), ¬UniquePathsOfLength H length

/-! ### The infinite counterexample -/

private def pentagon : SimpleGraph ℕ where
  Adj u v := u < 5 ∧ v < 5 ∧ ((u + 1) % 5 = v ∨ (v + 1) % 5 = u)
  symm := ⟨by intro u v; tauto⟩
  loopless := ⟨by intro u h; change u < 5 ∧ u < 5 ∧ _ at h; omega⟩

private def addCommonNeighbor (H : SimpleGraph ℕ) (x y z : ℕ) : SimpleGraph ℕ :=
  H ⊔ edge z x ⊔ edge z y

private theorem addCommonNeighbor_adj (H : SimpleGraph ℕ) {x y z u v : ℕ}
    (hx : x ≠ z) (hy : y ≠ z) :
    (addCommonNeighbor H x y z).Adj u v ↔
      H.Adj u v ∨ (u = z ∧ (v = x ∨ v = y)) ∨ (v = z ∧ (u = x ∨ u = y)) := by
  simp only [addCommonNeighbor, sup_adj, edge_adj]
  grind

private noncomputable def friendshipStage : ℕ → SimpleGraph ℕ
  | 0 => pentagon
  | n + 1 =>
    let H := friendshipStage n
    let (x, y) := Nat.unpair n
    if x ≠ y ∧ ¬∃ w, H.Adj x w ∧ H.Adj y w then addCommonNeighbor H x y (n + 5)
    else H

private theorem friendshipStage_succ_le (n : ℕ) :
    friendshipStage n ≤ friendshipStage (n + 1) := by
  simp only [friendshipStage]
  split
  · exact le_sup_left.trans le_sup_left
  · exact le_rfl

private theorem friendshipStage_mono : Monotone friendshipStage :=
  monotone_nat_of_le_succ friendshipStage_succ_le

private theorem friendshipStage_bounded (n u v : ℕ) (h : (friendshipStage n).Adj u v) :
    u < n + 5 ∧ v < n + 5 := by
  induction n with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ n ih =>
    have hx := Nat.unpair_left_le n
    have hy := Nat.unpair_right_le n
    simp only [friendshipStage] at h
    split at h
    · rw [addCommonNeighbor_adj _ (by omega) (by omega)] at h
      rcases h with h | h | h
      · obtain ⟨_, _⟩ := ih h
        omega
      · grind
      · grind
    · obtain ⟨_, _⟩ := ih h
      omega

private theorem friendshipStage_stable {n u v : ℕ} (hu : u < n + 5) (hv : v < n + 5) :
    (friendshipStage (n + 1)).Adj u v ↔ (friendshipStage n).Adj u v := by
  have hx := Nat.unpair_left_le n
  have hy := Nat.unpair_right_le n
  simp only [friendshipStage]
  split
  · rw [addCommonNeighbor_adj _ (by omega) (by omega)]
    grind
  · rfl

private theorem friendshipStage_unique (n : ℕ) {u v a b : ℕ} (huv : u ≠ v)
    (hua : (friendshipStage n).Adj u a) (hva : (friendshipStage n).Adj v a)
    (hub : (friendshipStage n).Adj u b) (hvb : (friendshipStage n).Adj v b) : a = b := by
  induction n with
  | zero =>
    change u < 5 ∧ a < 5 ∧ _ at hua
    change v < 5 ∧ a < 5 ∧ _ at hva
    change u < 5 ∧ b < 5 ∧ _ at hub
    change v < 5 ∧ b < 5 ∧ _ at hvb
    omega
  | succ n ih =>
    have hx := Nat.unpair_left_le n
    have hy := Nat.unpair_right_le n
    by_cases hnew : (Nat.unpair n).1 ≠ (Nat.unpair n).2 ∧
        ¬∃ w, (friendshipStage n).Adj (Nat.unpair n).1 w ∧
          (friendshipStage n).Adj (Nat.unpair n).2 w
    · have heq : friendshipStage (n + 1) =
          addCommonNeighbor (friendshipStage n) (Nat.unpair n).1 (Nat.unpair n).2 (n + 5) :=
        ite_eq_left hnew
      simp only [heq, addCommonNeighbor_adj _ (show (Nat.unpair n).1 ≠ n + 5 by omega)
        (show (Nat.unpair n).2 ≠ n + 5 by omega)] at hua hva hub hvb
      have hbound {i j : ℕ} (h : (friendshipStage n).Adj i j) :
          i ≠ n + 5 ∧ j ≠ n + 5 := by
        obtain ⟨_, _⟩ := friendshipStage_bounded n i j h
        omega
      have hmissing (w : ℕ) : ¬((friendshipStage n).Adj w (Nat.unpair n).1 ∧
          (friendshipStage n).Adj w (Nat.unpair n).2) :=
        fun h => hnew.2 ⟨w, h.1.symm, h.2.symm⟩
      have hu := hmissing u
      have hv := hmissing v
      grind
    · have heq : friendshipStage (n + 1) = friendshipStage n := ite_eq_right hnew
      simp only [heq] at hua hva hub hvb
      exact ih hua hva hub hvb

private noncomputable def infiniteFriendship : SimpleGraph ℕ := ⨆ n, friendshipStage n

private theorem infiniteFriendship_adj_iff {n u v : ℕ} (hu : u < n + 5) (hv : v < n + 5) :
    infiniteFriendship.Adj u v ↔ (friendshipStage n).Adj u v := by
  rw [infiniteFriendship, iSup_adj]
  refine ⟨?_, fun h => ⟨n, h⟩⟩
  rintro ⟨m, hm⟩
  by_cases hmn : m ≤ n
  · exact friendshipStage_mono hmn hm
  · have stable : ∀ m ≥ n, (friendshipStage m).Adj u v → (friendshipStage n).Adj u v := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact id
      | succ k hk ih =>
        exact fun h => ih ((friendshipStage_stable (n := k) (by omega) (by omega)).mp h)
    exact stable m (by omega) hm

private theorem infiniteFriendship_unique : UniqueCommonNeighbors infiniteFriendship := by
  intro u v huv
  let n := Nat.pair u v
  have hp : Nat.unpair n = (u, v) := Nat.unpair_pair u v
  have hfound : ∃ w, (friendshipStage (n + 1)).Adj u w ∧ (friendshipStage (n + 1)).Adj v w := by
    by_cases h : ∃ w, (friendshipStage n).Adj u w ∧ (friendshipStage n).Adj v w
    · obtain ⟨w, hu, hv⟩ := h
      exact ⟨w, friendshipStage_succ_le n hu, friendshipStage_succ_le n hv⟩
    · have hu : u ≠ n + 5 := by have := Nat.left_le_pair u v; dsimp [n]; omega
      have hv : v ≠ n + 5 := by have := Nat.right_le_pair u v; dsimp [n]; omega
      refine ⟨n + 5, ?_⟩
      simp [friendshipStage, hp, huv, h, addCommonNeighbor_adj _ hu hv]
  obtain ⟨a, hua, hva⟩ := hfound
  refine ⟨a, ⟨iSup_adj.mpr ⟨_, hua⟩, iSup_adj.mpr ⟨_, hva⟩⟩, ?_⟩
  rintro b ⟨hub, hvb⟩
  let m := u + v + a + b
  have hu : u < m + 5 := by dsimp [m]; omega
  have hv : v < m + 5 := by dsimp [m]; omega
  have ha : a < m + 5 := by dsimp [m]; omega
  have hb : b < m + 5 := by dsimp [m]; omega
  exact friendshipStage_unique m huv
    ((infiniteFriendship_adj_iff hu hb).mp hub)
    ((infiniteFriendship_adj_iff hv hb).mp hvb)
    ((infiniteFriendship_adj_iff hu ha).mp (iSup_adj.mpr ⟨_, hua⟩))
    ((infiniteFriendship_adj_iff hv ha).mp (iSup_adj.mpr ⟨_, hva⟩))

/-- The friendship theorem fails on a countably infinite vertex set. -/
theorem exists_infinite_friendship_without_politician :
    ∃ H : SimpleGraph ℕ, UniqueCommonNeighbors H ∧ ¬ExistsPolitician H := by
  refine ⟨infiniteFriendship, infiniteFriendship_unique, ?_⟩
  rintro ⟨v, hv⟩
  by_cases hv5 : v < 5
  · let w := (v + 2) % 5
    have hw : w < 5 := by dsimp [w]; omega
    have hne : v ≠ w := by dsimp [w]; omega
    have h := (infiniteFriendship_adj_iff (n := 0) hv5 hw).mp (hv w hne)
    change _ ∧ _ ∧ ((v + 1) % 5 = w ∨ (w + 1) % 5 = v) at h
    dsimp [w] at h
    omega
  · let n := v - 5
    have heq : v = n + 5 := by dsimp [n]; omega
    have h0 := (infiniteFriendship_adj_iff (n := n + 1) (by omega) (by omega)).mp
      (hv 0 (by omega))
    have h1 := (infiniteFriendship_adj_iff (n := n + 1) (by omega) (by omega)).mp
      (hv 1 (by omega))
    have h2 := (infiniteFriendship_adj_iff (n := n + 1) (by omega) (by omega)).mp
      (hv 2 (by omega))
    have hx := Nat.unpair_left_le n
    have hy := Nat.unpair_right_le n
    have hbound {w : ℕ} (h : (friendshipStage n).Adj v w) : False := by
      have := (friendshipStage_bounded n v w h).1
      omega
    by_cases hnew : (Nat.unpair n).1 ≠ (Nat.unpair n).2 ∧
        ¬∃ w, (friendshipStage n).Adj (Nat.unpair n).1 w ∧
          (friendshipStage n).Adj (Nat.unpair n).2 w
    · have hs : friendshipStage (n + 1) =
          addCommonNeighbor (friendshipStage n) (Nat.unpair n).1 (Nat.unpair n).2 (n + 5) :=
        ite_eq_left hnew
      simp only [hs, addCommonNeighbor_adj _ (show (Nat.unpair n).1 ≠ n + 5 by omega)
        (show (Nat.unpair n).2 ≠ n + 5 by omega)] at h0 h1 h2
      grind
    · have hs : friendshipStage (n + 1) = friendshipStage n := ite_eq_right hnew
      exact hbound (hs ▸ h0)

end chapter44
