import FastCertified
namespace PowerfulEuclid.Three
structure Tiny where
  a : CertifiedRoot
  b : CertifiedRoot
  c : CertifiedRoot
  factors : List Simple
def Tiny.entry (v : Tiny) : Entry := ⟨v.a.v,v.b.v,v.c.v,v.factors⟩
def Tiny.value (v : Tiny) := v.entry.triple.d
def Tiny.test (v : Tiny) : Bool :=
  let z:=v.entry.triple
  decide ((z.a.p^3).Coprime (z.b.p^3) ∧ (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
    !(z.rs.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))
theorem Tiny.sound (v : Tiny) (ok : v.test=true) : ExcludesDivisor v.value := by
  apply v.entry.decided
  apply quick_ok
  obtain ⟨math,test⟩ := Bool.and_eq_true_iff.mp ok
  simp only [quick,Bool.and_eq_true]
  exact ⟨⟨⟨⟨v.a.correct,v.b.correct⟩,v.c.correct⟩,math⟩,test⟩

theorem tabulated {xs : List Tiny} (test : xs.all Tiny.test=true) : ∀ D∈xs.map Tiny.value, ExcludesDivisor D := by
  intro D hit
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hit
  exact v.sound (List.all_eq_true.mp test v mem)

theorem append_table {a b : List ℕ} (ha : ∀ d∈a,ExcludesDivisor d) (hb : ∀ d∈b,ExcludesDivisor d) :
    ∀ d∈(a++b),ExcludesDivisor d := by
  intro d hd;rcases List.mem_append.mp hd with h|h
  · exact ha _ h
  · exact hb _ h
end PowerfulEuclid.Three
