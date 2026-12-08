import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-- The third largest real adjacency eigenvalue, counted with multiplicity. -/
noncomputable def NikiforovQ211.lambdaThree {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  let i : Fin n := ⟨2, Nat.lt_of_succ_le hn⟩
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀
    (Fin.cast (Fintype.card_fin n).symm i)

/-- The normalized third adjacency eigenvalues over all graph orders at least three. -/
def NikiforovQ211.normalizedValues : Set ℝ :=
  {x | ∃ (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n)),
    x = NikiforovQ211.lambdaThree hn G / (n : ℝ)}

/-- Nikiforov, Extrema of graph eigenvalues, Question 2.11. -/
def wishpool_target_prop : Prop :=
  sSup NikiforovQ211.normalizedValues = (1 : ℝ) / 3
