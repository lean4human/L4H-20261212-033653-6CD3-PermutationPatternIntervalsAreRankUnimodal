/-
Adapted from 1337isnot1337/solved-conjectures, commit e4222492a39da7920aa84e5d3e34a075a7f3397b.
Source file lean/Conjectures/McNamaraSteingrimssonSumAssoc.lean.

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

import Conjectures.McNamaraSteingrimssonTwoSummandInterval

namespace McNamaraSteingrimsson

theorem castPermutation_directSum_right {m n n' : ℕ} (h : n=n')
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    castPermutation (congrArg (m+·) h) (directSumPermutation p q) =
      directSumPermutation p (castPermutation h q) := by
  subst n'
  rfl

/-- Reassociation does not change an actual direct-sum permutation. -/
theorem directSumPermutation_assoc {a b c : ℕ}
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (r : Equiv.Perm (Fin c)) :
    castPermutation (Nat.add_assoc a b c) (directSumPermutation (directSumPermutation p q) r) =
      directSumPermutation p (directSumPermutation q r) := by
  let e := Nat.add_assoc a b c
  apply Equiv.ext
  intro i
  rw [castPermutation_apply]
  change Fin.cast e (directSumPermutation (directSumPermutation p q) r (Fin.cast e.symm i)) =
    directSumPermutation p (directSumPermutation q r) i
  let goal (i : Fin (a+(b+c))) :=
    Fin.cast e (directSumPermutation (directSumPermutation p q) r (Fin.cast e.symm i)) =
      directSumPermutation p (directSumPermutation q r) i
  change goal i
  refine Fin.addCases (motive := goal) ?_ (fun j => ?_) i
  · intro x
    have h (x : Fin a) :
        Fin.cast e.symm (Fin.castAdd (b+c) x)=Fin.castAdd c (Fin.castAdd b x) := Fin.ext rfl
    dsimp only [goal]
    rw [h,directSum_castAdd,directSum_castAdd,directSum_castAdd]
    exact Fin.ext rfl
  · refine Fin.addCases (motive := fun j => goal (Fin.natAdd a j)) ?_ ?_ j
    · intro x
      have h (x : Fin b) :
          Fin.cast e.symm (Fin.natAdd a (Fin.castAdd c x))=
            Fin.castAdd c (Fin.natAdd a x) := Fin.ext rfl
      dsimp only [goal]
      rw [h,directSum_castAdd,directSum_natAdd,directSum_natAdd,directSum_castAdd]
      exact Fin.ext rfl
    · intro x
      have h (x : Fin c) :
          Fin.cast e.symm (Fin.natAdd a (Fin.natAdd b x))=Fin.natAdd (a+b) x := by
        apply Fin.ext
        change a+(b+x.val)=a+b+x.val
        omega
      dsimp only [goal]
      rw [h,directSum_natAdd,directSum_natAdd,directSum_natAdd]
      apply Fin.ext
      change a+b+(r x).val=a+(b+(r x).val)
      omega

end McNamaraSteingrimsson
