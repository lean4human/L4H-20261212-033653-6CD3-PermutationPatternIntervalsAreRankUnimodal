/-
Adapted from 1337isnot1337/solved-conjectures, commit e4222492a39da7920aa84e5d3e34a075a7f3397b.
Source file lean/Conjectures/McNamaraSteingrimssonLaterFamilyBasic.lean.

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

import Conjectures.McNamaraSteingrimssonReplacedBlocks
import Conjectures.McNamaraSteingrimssonFirstFamilyConverse

namespace McNamaraSteingrimsson

theorem replacedProduct_pattern_between {n A K r : ℕ}
    (miss : Fin (n+1)) {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    {x : Equiv.Perm (Fin r)} (hAK : A≤K) (hrK : r≤K) (hx : ClassicalPattern x p) :
    let b := blockPermutation (replacedWidths_le miss hAK hrK) (replacedOrder miss a p x)
    ClassicalPattern (repeatedPattern n a p hAK) b ∧
      ClassicalPattern b (repeatedPattern (n+1) a p hAK) := by
  let q := replacedOrder miss a p x
  refine ⟨?_,?_⟩
  · apply classicalPattern_of_block_matches (repeatedWidths_le hAK) (replacedWidths_le miss hAK hrK)
      (repeatedOrders a p) q (skipBlockLabel miss) (skipBlockLabel_strictMono miss)
    intro i
    refine Fin.cases (motive := fun i => ClassicalPattern (repeatedOrders (n := n) a p i)
      (q (skipBlockLabel miss i))) ((classicalPattern_same_size_iff_eq a a).mpr rfl) (fun j => ?_) i
    let k := miss.succAbove j
    have hk := Fin.succAbove_ne miss j
    change ClassicalPattern p (q k.succ)
    apply (classicalPattern_cast_right (replacedWidths_present miss k hk) _ _).mp
    rw [replacedOrder_present miss k hk a p x]
    exact (classicalPattern_same_size_iff_eq _ _).mpr rfl
  · apply classicalPattern_of_block_matches (replacedWidths_le miss hAK hrK) (repeatedWidths_le hAK)
      q (repeatedOrders a p) id strictMono_id
    intro i
    refine Fin.cases (motive := fun i => ClassicalPattern (q i) (repeatedOrders (n := n+1) a p i))
      ((classicalPattern_same_size_iff_eq a a).mpr rfl) (fun j => ?_) i
    change ClassicalPattern (q j.succ) p
    by_cases hj : j=miss
    · subst j
      apply (classicalPattern_cast_left (replacedWidths_absent miss) _ _).mp
      rwa [replacedOrder_absent miss a p x]
    · apply (classicalPattern_cast_left (replacedWidths_present miss j hj) _ _).mp
      rw [replacedOrder_present miss j hj a p x]
      exact (classicalPattern_same_size_iff_eq _ _).mpr rfl

abbrev LaterOmissionData (n : ℕ) {K : ℕ} (p : Equiv.Perm (Fin K)) (r : ℕ) :=
  {j : Fin (n+1) // j≠0} × PatternDownsetAt p r

/-- Insert one proper long-block pattern at the chosen nonfirst slot. -/
noncomputable def laterOmissionMap {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A≤K) (hrK : r≤K) (y : LaterOmissionData n p r) :
    AbsoluteInterval (repeatedPattern n a p hAK) (repeatedPattern (n+1) a p hAK) (A+n*K+r) := by
  let j := y.1.val
  let q := replacedOrder j a p y.2.val
  let e := replacedWidths_card (A := A) (K := K) (r := r) j
  let b := blockPermutation (replacedWidths_le j hAK hrK) q
  have h := replacedProduct_pattern_between (a := a) j hAK hrK y.2.property
  exact ⟨castPermutation e b, (classicalPattern_cast_right e _ _).mpr h.1,
    (classicalPattern_cast_left e _ _).mpr h.2⟩

theorem laterOmissionMap_has_component {n A K r : ℕ}
    {a : Equiv.Perm (Fin A)} {p : Equiv.Perm (Fin K)}
    (hAK : A≤K) (hrK : r≤K) (hK : 0<K) (hp : BeginsWithMaximum p)
    (y : LaterOmissionData n p r) :
    CanonicalComponent (laterOmissionMap (a := a) hAK hrK y).val A (A+K) := by
  let j := y.1.val
  let q := replacedOrder j a p y.2.val
  let e := replacedWidths_card (A := A) (K := K) (r := r) j
  let hW := replacedWidths_le j hAK hrK
  have hne : (0 : Fin (n+1))≠j := Ne.symm y.1.property
  have he := replacedWidths_present (A := A) (K := K) (r := r) j 0 hne
  have hmax : BeginsWithMaximum (q (0 : Fin (n+1)).succ) := by
    apply (beginsWithMaximum_cast_iff he _).mp
    rwa [replacedOrder_present j 0 hne a p y.2.val]
  change CanonicalComponent (castPermutation e (blockPermutation hW q)) A (A+K)
  apply (canonicalComponent_cast_iff e _ _ _).mpr
  exact later_omission_component_at_short_width hW q hK rfl he hmax

end McNamaraSteingrimsson
