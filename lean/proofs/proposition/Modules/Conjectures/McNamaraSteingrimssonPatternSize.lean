/-
Adapted from 1337isnot1337/solved-conjectures, commit e4222492a39da7920aa84e5d3e34a075a7f3397b.
Source file lean/Conjectures/McNamaraSteingrimssonPatternSize.lean.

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

import Conjectures.McNamaraSteingrimssonNormalize
import Mathlib.Order.Preorder.Finite

namespace McNamaraSteingrimsson

theorem classicalPattern_size_le {m n : ℕ} {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (h : ClassicalPattern p q) : m≤n := by
  obtain ⟨f,hf,_⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective

theorem classicalPattern_same_size_iff_eq {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    ClassicalPattern p q ↔ p=q := by
  constructor
  · rintro ⟨f,hf,ho⟩
    have he : f=id := hf.eq_id
    subst f
    have ht : StrictMono (q ∘ p.symm) := by
      intro i j h
      have h' : p (p.symm i)<p (p.symm j) := by simpa using h
      exact (ho _ _).mp h'
    have h' := ht.eq_id
    apply Equiv.ext
    intro i
    have h := congrFun h' (p i)
    simpa using h.symm
  · rintro rfl
    exact ⟨id,strictMono_id,fun _ _ => Iff.rfl⟩

end McNamaraSteingrimsson
