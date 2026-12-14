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

private theorem refute_at_interval {m n d : ℕ}
    (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n))
    (hab : ClassicalPattern a b) (hd : n-m = d)
    (hbad : ¬ IsRankUnimodal (intervalRankCard a b) d) : ¬ wishpool_target_prop := by
  intro h
  apply hbad
  rw [← hd]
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

private theorem length_difference {m n : ℕ} (hm : m = 109051) (hn : n = 109118) :
    n-m = 67 := (congrArg₂ Nat.sub hn hm).trans (show 109118-109051=67 from rfl)

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  refute_at_interval writtenSigma writtenTau writtenInterval_not_rankUnimodal.1
    (length_difference written_repeated_endpoint_sizes.1 written_repeated_endpoint_sizes.2)
    writtenInterval_not_rankUnimodal.2.2.2.2
