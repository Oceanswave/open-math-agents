import SevenPackedAll
import Row7Pop
namespace PrimeFourthUniversal.Compact.Row7
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 16000 in
theorem count88 : missed 88=3034186 := by
  have enough (offset : ℕ) : 7<(terminal [(guard 7 716306294,0)] (build 7 716306294)).length ∧
      716306294+offset≤base 7+offset+(slot (terminal [(guard 7 716306294,0)] (build 7 716306294)) 7).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=88) (k:=7) (b:=716306294) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) PrimeFourthCover.Seven.all_seven
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row7
