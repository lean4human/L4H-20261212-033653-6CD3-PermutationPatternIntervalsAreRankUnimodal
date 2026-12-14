/-
Adapted from 1337isnot1337/solved-conjectures, commit e4222492a39da7920aa84e5d3e34a075a7f3397b.
Source file lean/Conjectures/McNamaraSteingrimssonLiteralInterval.lean.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Conjectures.McNamaraSteingrimssonDirectSum
import Conjectures.McNamaraSteingrimssonNormalize

namespace McNamaraSteingrimsson

/-- Distinct permutations in one rank of the closed classical pattern
interval. This is a subtype of permutations, not a subtype of occurrences. -/
def IntervalRank {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (r : ℕ) :=
  {x : Equiv.Perm (Fin (m+r)) // ClassicalPattern p x ∧ ClassicalPattern x q}

noncomputable def intervalRankCard {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (r : ℕ) : ℕ :=
  Nat.card (IntervalRank p q r)

/-- Weak unimodality, with adjacent equalities permitted on either side of a mode. -/
def IsRankUnimodal (a : ℕ→ℕ) (d : ℕ) : Prop :=
  ∃ peak : ℕ, peak ≤ d ∧ (∀ i < peak, a i ≤ a (i+1)) ∧
    ∀ i : ℕ, peak ≤ i → i < d → a (i+1) ≤ a i

theorem rank_dip_not_unimodal {a : ℕ→ℕ} {r d : ℕ} (hr : r+2≤d)
    (hL : a (r+1)<a r) (hR : a (r+1)<a (r+2)) :
    ¬IsRankUnimodal a d := by
  rintro ⟨peak,hpeak,hinc,hdec⟩
  by_cases h : r<peak
  · exact (not_le_of_gt hL) (hinc r h)
  · exact (not_le_of_gt hR) (hdec (r+1) (by omega) (by omega))

def orderedSumPower {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (t : ℕ) → Equiv.Perm (Fin (t*n))
  | 0 => Equiv.refl _
  | t+1 => (Nat.succ_mul t n).symm ▸ directSumPermutation (orderedSumPower p t) p

theorem source_rank_dip {m : ℕ} {p : Equiv.Perm (Fin m)}
    {q : Equiv.Perm (Fin (m+67))}
    (h44 : intervalRankCard p q 44=8598793292661)
    (h45 : intervalRankCard p q 45=8598464986146)
    (h46 : intervalRankCard p q 46=8599053474845) :
    ¬IsRankUnimodal (intervalRankCard p q) 67 := by
  apply rank_dip_not_unimodal (r := 44) (by decide)
  · rw [h44,h45]
    decide
  · rw [h45,h46]
    decide

end McNamaraSteingrimsson
