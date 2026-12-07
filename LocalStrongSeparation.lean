import SeparationSegments
open private MinkowskiSeparation.control from SeparationPruning
open private MinkowskiSeparation.mid_value from SeparationBranch
namespace MinkowskiSeparation.Strong
open OMA.S_oeis_a048820
def region (x : ℝ) := 27549<65536*x ∧ 65536*x<27550
def Goal (Q : ℕ) (s : Box) : Prop := ∀ {n i : ℕ},i<2^n → s=mesh n i →
  ∀ {f : ℝ→ℝ},IsMinkowskiQuestionMark f → ∀ p q : ℕ, q ≤ Q → Interior s p q → region ((p:ℝ)/q) →
    1/(q:ℝ)^2 < |f ((p:ℝ)/q)-(p:ℝ)/q|

def skip (s : Box) : Prop := 65536*s.c  ≤  27549*s.d ∨ 27550*s.b  ≤  65536*s.a
def up (s : Box) : Prop :=
  let t:=s.b+s.d
  s.m*s.d+t*t*s.m*s.c < t*t*s.j*s.d
def down (s : Box) : Prop :=
  let t:=s.b+s.d
  s.m*s.b+t*t*(s.j+1)*s.b < t*t*s.m*s.a
def mid (s : Box) : Prop :=
  let p:=s.a+s.c
  let q:=s.b+s.d
  let m:=2*s.m
  let j:=2*s.j+1
  65536*p ≤ 27549*q ∨ 27550*q ≤ 65536*p ∨ m+q*m*p<q*q*j ∨ m+q*q*j<q*m*p

private theorem skip_sound {s Q} (cut : skip s) : Goal Q s := by
  intro n i hi es f hf p q hq h win
  obtain ⟨l,r⟩:=win
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have br : 0<(s.b:ℝ):=by exact_mod_cast h.bp
  have dr : 0<(s.d:ℝ):=by exact_mod_cast h.dp
  have lo : (s.a:ℝ)/s.b<(p:ℝ)/q:=(div_lt_div_iff₀ br qr).mpr (by rw [mul_comm (p:ℝ)];exact_mod_cast h.first)
  have hi' : (p:ℝ)/q<(s.c:ℝ)/s.d:=(div_lt_div_iff₀ qr dr).mpr (by exact_mod_cast h.last)
  rcases cut with low|high
  · have below : (s.c:ℝ)/s.d ≤ 27549/65536:=(div_le_div_iff₀ dr (by norm_num)).mpr
      (by exact_mod_cast (by nlinarith only [low] : s.c*65536 ≤ 27549*s.d))
    linarith only [below,hi',l]
  · have above : (27550:ℝ)/65536 ≤ s.a/s.b:=(div_le_div_iff₀ (by norm_num) br).mpr
      (by exact_mod_cast (by nlinarith only [high] : 27550*s.b ≤ s.a*65536))
    linarith only [above,lo,r]

private theorem positive_gap {q t x y l u : ℝ} (ht : 0<t) (hqt : t ≤ q) (hx : x ≤ u) (hy : l ≤ y)
    (gap : 1/t^2<l-u) : 1/q^2 < |y-x| := by
  calc
    1/q^2  ≤  1/t^2 := by gcongr
    _ < l-u := gap
    _  ≤  y-x := by linarith
    _  ≤  |y-x| := le_abs_self _

private theorem exterior {s Q} (cut : up s ∨ down s) : Goal Q s := by
  intro n i hi es f hf p q hq h win
  have b : 0<(s.b:ℝ):=by exact_mod_cast h.bp
  have d : 0<(s.d:ℝ):=by exact_mod_cast h.dp
  have m : 0<(s.m:ℝ):=by exact_mod_cast h.mp
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have t : 0<(s.b:ℝ)+s.d:=by positivity
  have tq : (s.b:ℝ)+s.d ≤ q:=by exact_mod_cast h.den
  obtain ⟨yl,yu⟩:=MinkowskiSeparation.control hi es hf h
  rcases cut with U|D
  · have xu : (p:ℝ)/q ≤ s.c/s.d:=(div_le_div_iff₀ qr d).mpr (by exact_mod_cast h.last.le)
    apply positive_gap t tq xu yl
    have g : (s.m:ℝ)*s.d+(s.b+s.d:ℝ)*(s.b+s.d)*s.m*s.c<(s.b+s.d:ℝ)*(s.b+s.d)*s.j*s.d:=by exact_mod_cast U
    field_simp;nlinarith only [g]
  · have xl : (s.a:ℝ)/s.b ≤ (p:ℝ)/q:=(div_le_div_iff₀ b qr).mpr (by rw [mul_comm (p:ℝ)];exact_mod_cast h.first.le)
    rw [abs_sub_comm]
    apply positive_gap t tq yu xl
    have g : (s.m:ℝ)*s.b+(s.b+s.d:ℝ)*(s.b+s.d)*(s.j+1)*s.b<(s.b+s.d:ℝ)*(s.b+s.d)*s.m*s.a:=by exact_mod_cast D
    field_simp;nlinarith only [g]

private theorem midpoint {s p q} (h : Interior s p q) (cut : mid s)
    (eqv : p*(s.b+s.d)=(s.a+s.c)*q) {n i} (hi : i<2^n) (es : s=mesh n i)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (win : region ((p:ℝ)/q)) :
    1/(q:ℝ)^2 < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  let u:=s.a+s.c
  let t:=s.b+s.d
  let j:=2*s.j+1
  let m:=2*s.m
  have tp : 0<t:=Nat.add_pos_left h.bp _
  have mp : 0 < m:=Nat.mul_pos (by decide) h.mp
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have tr : 0<(t:ℝ):=by exact_mod_cast tp
  have mr : 0<(m:ℝ):=by exact_mod_cast mp
  have tq : (t:ℝ) ≤ q:=by exact_mod_cast h.den
  have same : (p:ℝ)/q=(u:ℝ)/t:=(div_eq_div_iff qr.ne' tr.ne').mpr (by exact_mod_cast eqv)
  rw [same] at win ⊢
  obtain ⟨lo,hi'⟩:=win
  rw [show f ((u:ℝ)/t)=(j:ℝ)/m from MinkowskiSeparation.mid_value hi es hf]
  rcases cut with l|r|high|low
  · have l' : 65536*(u:ℝ) ≤ 27549*t:=by exact_mod_cast l
    field_simp at lo;linarith
  · have r' : 27550*(t:ℝ) ≤ 65536*u:=by exact_mod_cast r
    field_simp at hi';linarith
  · apply positive_gap tr tq le_rfl le_rfl
    have g : (m:ℝ)+t*m*u<(t:ℝ)*t*j:=by exact_mod_cast high
    field_simp;nlinarith only [g]
  · rw [abs_sub_comm]
    apply positive_gap tr tq le_rfl le_rfl
    have g : (m:ℝ)+(t:ℝ)*t*j<t*m*u:=by exact_mod_cast low
    field_simp;nlinarith only [g]

private theorem fork {Q s} (pass : mid s) (l : Goal Q s.left) (r : Goal Q s.right) : Goal Q s := by
  intro n i hi es f hf p q hq h win
  rcases lt_trichotomy (p*(s.b+s.d)) ((s.a+s.c)*q) with low|e|high
  · apply l (n:=n+1) (i:=2*i) (by rw [pow_succ];omega) (by rw [mesh_left,←es]) hf p q hq _ win
    exact ⟨h.bp,Nat.add_pos_left h.bp _,Nat.mul_pos (by decide) h.mp,h.qp,h.first,low,
      (by change s.b*(s.a+s.c)=s.a*(s.b+s.d)+1;nlinarith only [h.determinant])⟩
  · exact midpoint h pass e hi es hf win
  · apply r (n:=n+1) (i:=2*i+1) (by rw [pow_succ];omega) (by rw [mesh_right,←es]) hf p q hq _ win
    exact ⟨Nat.add_pos_left h.bp _,h.dp,Nat.mul_pos (by decide) h.mp,h.qp,(by simpa only [Box.right,Nat.mul_comm p] using high),h.last,
      (by change (s.b+s.d)*s.c=(s.a+s.c)*s.d+1;nlinarith only [h.determinant])⟩

instance {s} : Decidable (skip s) := by unfold skip;infer_instance
instance {s} : Decidable (up s) := by unfold up;infer_instance
instance {s} : Decidable (down s) := by unfold down;infer_instance
instance {s} : Decidable (mid s) := by unfold mid;infer_instance
def cut (Q : ℕ) (holes : List Box) (s : Box) :=
  decide (lowQ Q s ∨ skip s ∨ up s ∨ down s ∨ s∈holes)
def run (Q : ℕ) (holes : List Box) : ℕ→Box→Bool
  | 0,s=>cut Q holes s
  | n+1,s=>if cut Q holes s then true else decide (mid s) && run Q holes n s.left && run Q holes n s.right

theorem segment {Q holes n s} (ok : run Q holes n s=true) (resume_ : ∀ t∈holes,Goal Q t) : Goal Q s := by
  have finish {t : Box} (done_ : cut Q holes t=true) : Goal Q t:=by
    rcases of_decide_eq_true done_ with den|outside|above|below|member
    · intro n i hi es f hf p q hq h
      have b:=h.den;unfold lowQ at den;omega
    · exact skip_sound outside
    · exact exterior (Or.inl above)
    · exact exterior (Or.inr below)
    · exact @resume_ t member
  induction n generalizing s with
  | zero=>exact @finish s ok
  | succ n ih=>
    rw [run] at ok
    split at ok
    next e=>exact @finish s e
    next =>
      obtain ⟨⟨m,l⟩,r⟩:=by simpa only [Bool.and_eq_true] using ok
      exact @fork Q s (of_decide_eq_true m) (@ih _ l) (@ih _ r)
end MinkowskiSeparation.Strong

