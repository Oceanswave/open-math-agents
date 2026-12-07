import SimpleCRT
namespace PowerfulEuclid.Three
open PowerfulCRT
structure CertifiedRoot where
  v : RootData
  correct : v.ok=true
structure Core where
  a : CertifiedRoot
  b : CertifiedRoot
  c : CertifiedRoot
  first : ℕ
  last : ℕ
  factors : List Simple
def Core.entry (v : Core) : Entry := ⟨v.a.v,v.b.v,v.c.v,v.factors⟩
def Core.code (v : Core) : Coded := ⟨v.entry,v.first,v.last⟩
def Core.test (v : Core) :=
  let z:=v.entry.triple
  goodCoeff (z.a.p^3) (z.b.p^3) v.first &&
    goodCoeff (z.a.p^3*z.b.p^3) (z.c.p^3) v.last && decide (2*1325648472^2<z.d^3) &&
    !(v.code.data.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))
theorem Core.sound (v : Core) (pass : v.test=true) : ExcludesDivisor v.entry.triple.d := by
  apply v.code.sound
  obtain ⟨⟨⟨f,l⟩,big⟩,last⟩ := by simpa only [Core.test,Bool.and_eq_true] using pass
  simp only [Coded.accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v.a.correct,v.b.correct⟩,v.c.correct⟩,f⟩,l⟩,big⟩,last⟩
end PowerfulEuclid.Three
