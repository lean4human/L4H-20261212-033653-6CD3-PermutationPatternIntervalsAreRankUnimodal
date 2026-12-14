import Target
import Conjectures.McNamaraSteingrimssonRankUnimodalityFalse

open McNamaraSteingrimsson

private def pattern {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) : Prop :=
  ∃ positions : Fin m ↪o Fin n,
    ∀ i j : Fin m, a i < a j ↔ b (positions i) < b (positions j)

private theorem pattern_iff {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) :
    pattern a b ↔ ClassicalPattern a b := by
  constructor
  · rintro ⟨positions, h⟩
    exact ⟨positions, positions.strictMono, h⟩
  · rintro ⟨positions, hmono, h⟩
    exact ⟨OrderEmbedding.ofStrictMono positions hmono, h⟩

private noncomputable def absoluteRankCount {m n : ℕ}
    (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => pattern a τ ∧ pattern τ b)).card

private theorem rank_count_eq {m n : ℕ} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n))
    (r : ℕ) : absoluteRankCount a b (m + r) = intervalRankCard a b r := by
  classical
  let allowed := Finset.univ.filter (fun τ : Equiv.Perm (Fin (m + r)) =>
    pattern a τ ∧ pattern τ b)
  change allowed.card = Nat.card (IntervalRank a b r)
  have h : Nat.card (↥allowed) = allowed.card := by simp [Nat.card_eq_fintype_card]
  rw [← h]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro τ
  simp [allowed, pattern_iff]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply mcnamaraSteingrimsson_interval_rank_unimodality_false
  intro m n a b hab
  have hlo : pattern a b := (pattern_iff a b).mpr hab
  obtain ⟨peak, hmpeak, hpeakn, hinc, hdec⟩ := h m n a b hlo
  refine ⟨peak - m, by omega, ?_, ?_⟩
  · intro i hi
    rw [← rank_count_eq a b i, ← rank_count_eq a b (i + 1)]
    have h := hinc (m + i) (m + (i + 1)) (by omega) (by omega) (by omega)
    unfold absoluteRankCount pattern
    convert h using 4
  · intro i hi hn
    rw [← rank_count_eq a b i, ← rank_count_eq a b (i + 1)]
    have h := hdec (m + i) (m + (i + 1)) (by omega) (by omega) (by omega)
    unfold absoluteRankCount pattern
    convert h using 4
