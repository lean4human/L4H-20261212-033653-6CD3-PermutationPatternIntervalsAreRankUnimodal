/-
Adapted from 1337isnot1337/solved-conjectures, commit e4222492a39da7920aa84e5d3e34a075a7f3397b.
Source file lean/Conjectures/McNamaraSteingrimssonRanksExact.lean.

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

import Conjectures.McNamaraSteingrimssonWrittenRankEval

namespace McNamaraSteingrimsson

theorem writtenRankNum_44 : writtenRankNum 44=8598793292661 := by decide
theorem writtenRankNum_45 : writtenRankNum 45=8598464986146 := by decide
theorem writtenRankNum_46 : writtenRankNum 46=8599053474845 := by decide

theorem writtenRankCard_44 : writtenRankCard 44=8598793292661 := by
  have h := (writtenRankCard_exact_arithmetic 44 (by decide) (by decide)).trans writtenRankNum_44
  exact_mod_cast h

theorem writtenRankCard_45 : writtenRankCard 45=8598464986146 := by
  have h := (writtenRankCard_exact_arithmetic 45 (by decide) (by decide)).trans writtenRankNum_45
  exact_mod_cast h

theorem writtenRankCard_46 : writtenRankCard 46=8599053474845 := by
  have h := (writtenRankCard_exact_arithmetic 46 (by decide) (by decide)).trans writtenRankNum_46
  exact_mod_cast h

end McNamaraSteingrimsson
