import RationalJumpWord
import CapturedRationals8192
namespace MinkowskiSeparation.Jump
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

def Captured (s:Box) := ∀ {f:ℝ→ℝ},IsMinkowskiQuestionMark f → ∀ {p q:ℕ},0<p → p<q →
    Strong.region ((p:ℝ)/q) → |f ((p:ℝ)/q)-(p:ℝ)/q|≤1/(q:ℝ)^2 → Interior s p q

def Certified (s:Box) := Reach s ∧ Captured s
theorem first_cell : Captured Strong.terminal := by
  intro f hf p q hp pq win bad
  exact (@Strong.at8192 0 0 (by decide) rfl f hf p q
    ⟨by decide,by decide,by decide,by omega,by simpa [root] using hp,by simpa [root] using pq,by decide⟩ win bad).1

def Margin (s t:Box) : Prop :=
  let z:=s.b+s.d
  t.j*s.b*z^2+t.m*s.b<t.m*s.a*z^2 ∧ t.m*s.c*z^2+t.m*s.d<(t.j+1)*s.d*z^2

private theorem image_between {s t:Box} {p q:ℕ} {y:ℝ} (h:Interior s p q) (positive:0<t.m)
    (margin:Margin s t) (bad:|y-(p:ℝ)/q|≤1/(q:ℝ)^2) :
    (t.j:ℝ)/t.m<y ∧ y<((t.j:ℝ)+1)/t.m := by
  let z:=s.b+s.d
  have zz:0<z:=Nat.add_pos_left h.bp _
  have br : 0<(s.b:ℝ):=by exact_mod_cast h.bp
  have dr : 0<(s.d:ℝ):=by exact_mod_cast h.dp
  have mr : 0<(t.m:ℝ):=by exact_mod_cast positive
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have zr : 0<(z:ℝ):=by exact_mod_cast zz
  have cap : (z:ℝ)≤q:=by exact_mod_cast h.den
  have error : 1/(q:ℝ)^2≤1/(z:ℝ)^2:=by gcongr
  have xl : (s.a:ℝ)/s.b<(p:ℝ)/q:=(div_lt_div_iff₀ br qr).mpr (by rw [mul_comm (p:ℝ)];exact_mod_cast h.first)
  have xr : (p:ℝ)/q<(s.c:ℝ)/s.d:=(div_lt_div_iff₀ qr dr).mpr (by exact_mod_cast h.last)
  obtain ⟨low,high⟩:=abs_le.mp bad
  obtain ⟨l,r⟩:=margin
  have left : (t.j:ℝ)*s.b*(z:ℝ)^2+t.m*s.b<t.m*s.a*(z:ℝ)^2:=by exact_mod_cast l
  have right : (t.m:ℝ)*s.c*(z:ℝ)^2+t.m*s.d<((t.j:ℝ)+1)*s.d*(z:ℝ)^2:=by exact_mod_cast r
  have lift : (t.j:ℝ)/t.m+1/(z:ℝ)^2<(s.a:ℝ)/s.b:=by field_simp;nlinarith only [left]
  have fall : (s.c:ℝ)/s.d+1/(z:ℝ)^2<((t.j:ℝ)+1)/t.m:=by field_simp;nlinarith only [right]
  constructor <;> linarith only [low,high,error,xl,xr,lift,fall]

private theorem inside_of_image {n i p q:ℕ} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (hi:i<2^n) (hp:0<p) (pq:p<q)
    (lower:(i:ℝ)/2^n < f ((p:ℝ)/q)) (upper:f ((p:ℝ)/q) < ((i:ℝ)+1)/2^n) :
    Interior (mesh n i) p q := by
  obtain ⟨lm,lv⟩:=mesh_value hf hi.le
  obtain ⟨rm,rv⟩:=mesh_value hf (show i+1≤2^n by omega)
  have qr : 0<(q:ℝ):=by exact_mod_cast hp.trans pq
  have mem : (p:ℝ)/q∈Set.Icc (0:ℝ) 1:=
    ⟨by positivity,(div_le_one qr).mpr (by exact_mod_cast pq.le)⟩
  have left : point n i<(p:ℝ)/q:=by
    by_contra! h
    exact (not_lt_of_ge ((Orbit.increasing hf) mem lm h)) (lv ▸ lower)
  have right : (p:ℝ)/q<point n (i+1):=by
    by_contra! h
    have chk:=Orbit.increasing hf rm mem h
    rw [rv] at chk
    push_cast at chk
    linarith only [chk,upper]
  have br : 0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dr : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  refine ⟨positive ..,positive ..,pow_pos (by decide) _,by omega,?_,?_,oriented n i hi⟩
  · have h:=(div_lt_div_iff₀ br qr).mp left
    rw [mul_comm (p:ℝ)] at h
    exact_mod_cast h
  · exact_mod_cast (div_lt_div_iff₀ qr dr).mp right

theorem bridge {s t:Box} {w:Word} (now:Certified s) (word:w.Valid) (target:w.act s=t)
    (margin:Margin s t) : Certified t := by
  have reach : Reach t:=target ▸ word s now.1
  refine ⟨reach,?_⟩
  obtain ⟨n,i,hi,rfl⟩:=reach
  intro f hf p q hp pq reg bad
  have h:=now.2 hf hp pq reg bad
  obtain ⟨l,r⟩:=image_between h (show 0<(mesh n i).m by exact pow_pos (by decide) _) margin bad
  apply inside_of_image hf hi hp pq
  · simpa [mesh] using l
  · simpa [mesh] using r

theorem strong_separation {s:Box} (cert:Certified s) {Q:ℕ} (cut:Q<s.b+s.d)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (hp:0<p) (pq:p<q) (budget:q≤Q)
    (reg:Strong.region ((p:ℝ)/q)) : 1/(q:ℝ)^2 < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  by_contra! bad
  have h:=(cert.2 hf hp pq reg bad).den
  omega
end MinkowskiSeparation.Jump

