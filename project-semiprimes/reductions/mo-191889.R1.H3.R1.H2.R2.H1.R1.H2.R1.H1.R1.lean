import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H2_R1

/-! Exhaustive semiprime census for the larger factor d in the bounded quartic problem. The ranges are divided according to the number of admissible prime pairs. The projective short-vector certificates check each surviving pair. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ a d k x y:ℕ,a.Prime → a%8=1 → d.Prime → d%8=1 → a<d → a≤39427 →
    20480≤d → d<27648 → (a*d)%16=1 → 1520417≤a*d → a*d≤1554494099 →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=(a*d)^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

def H2 : Prop := ∀ a d k x y:ℕ,a.Prime → a%8=1 → d.Prime → d%8=1 → a<d → a≤39427 →
    27648≤d → d<32768 → (a*d)%16=1 → 1520417≤a*d → a*d≤1554494099 →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=(a*d)^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

def H3 : Prop := ∀ a d k x y:ℕ,a.Prime → a%8=1 → d.Prime → d%8=1 → a<d → a≤39427 →
    32768≤d → d<37888 → (a*d)%16=1 → 1520417≤a*d → a*d≤1554494099 →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=(a*d)^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

def H4 : Prop := ∀ a d k x y:ℕ,a.Prime → a%8=1 → d.Prime → d%8=1 → a<d → a≤39427 →
    37888≤d → d<43008 → (a*d)%16=1 → 1520417≤a*d → a*d≤1554494099 →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=(a*d)^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro run1 run2 run3 run4 a d k x y ap am dp dm lt aa dl du md big cap xp xy yp co eq limit
  by_cases h27648:d<27648
  · exact run1 a d k x y ap am dp dm lt aa (by omega) (by omega) md big cap xp xy yp co eq limit
  by_cases h32768:d<32768
  · exact run2 a d k x y ap am dp dm lt aa (by omega) (by omega) md big cap xp xy yp co eq limit
  by_cases h37888:d<37888
  · exact run3 a d k x y ap am dp dm lt aa (by omega) (by omega) md big cap xp xy yp co eq limit
  exact run4 a d k x y ap am dp dm lt aa (by omega) (by omega) md big cap xp xy yp co eq limit
end OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
