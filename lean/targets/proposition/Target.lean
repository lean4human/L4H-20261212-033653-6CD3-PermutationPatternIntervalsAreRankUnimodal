import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let containsPattern {m n : ℕ} (σ : Equiv.Perm (Fin m))
        (π : Equiv.Perm (Fin n)) : Prop :=
      ∃ positions : Fin m ↪o Fin n,
        ∀ i j : Fin m, σ i < σ j ↔ π (positions i) < π (positions j)
    ∀ (m n : ℕ) (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)),
      containsPattern σ π →
        let rankCount (k : ℕ) : ℕ :=
          (Finset.univ.filter fun τ : Equiv.Perm (Fin k) =>
            containsPattern σ τ ∧ containsPattern τ π).card
        ∃ peak : ℕ, m ≤ peak ∧ peak ≤ n ∧
          (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ peak → rankCount i ≤ rankCount j) ∧
          (∀ i j : ℕ, peak ≤ i → i ≤ j → j ≤ n → rankCount j ≤ rankCount i)
