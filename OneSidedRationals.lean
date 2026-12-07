import SeparationMesh
import NontrivialFixedIrrational
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

private theorem not_nat_ratio {x : ℝ} (irr : Irrational x) (a b : ℕ) :
    x≠(a:ℝ)/b := by
  intro e
  apply irr
  exact ⟨(a:ℚ)/b,by push_cast;exact e.symm⟩

private theorem approximate_farey {a b c d : ℕ} {x : ℝ}
    (bp : 0<b) (dp : 0<d) (det : b*c=a*d+1)
    (left : (a:ℝ)/b<x) (right : x<(c:ℝ)/d) (irr : Irrational x) :
    ∃ p q : ℕ, 0<q ∧ (a:ℝ)/b≤(p:ℝ)/q ∧ (p:ℝ)/q<x ∧ x-(p:ℝ)/q<1/(q:ℝ)^2 := by
  have br : 0<(b:ℝ):=by exact_mod_cast bp
  have dr : 0<(d:ℝ):=by exact_mod_cast dp
  have den : 0<(c:ℝ)-d*x:=by have h:=(lt_div_iff₀ dr).mp right;nlinarith only [h]
  have num : 0<(b:ℝ)*x-a:=by have h:=(div_lt_iff₀ br).mp left;nlinarith only [h]
  let t:=((b:ℝ)*x-a)/((c:ℝ)-d*x)
  let k:=⌊t⌋₊
  have bot : (k:ℝ)*((c:ℝ)-d*x)≤(b:ℝ)*x-a:=(le_div_iff₀ den).mp (Nat.floor_le (div_pos num den).le)
  have top : (b:ℝ)*x-a<((k:ℝ)+1)*((c:ℝ)-d*x):=(div_lt_iff₀ den).mp (Nat.lt_floor_add_one t)
  let p:=a+k*c
  let q:=b+k*d
  have qp : 0<q:=Nat.add_pos_left bp _
  have qr : 0<(q:ℝ):=by exact_mod_cast qp
  have ps : (p:ℝ)=a+(k:ℝ)*c:=by simp only [p,Nat.cast_add,Nat.cast_mul]
  have qs : (q:ℝ)=b+(k:ℝ)*d:=by simp only [q,Nat.cast_add,Nat.cast_mul]
  have det' : (b:ℝ)*c=a*d+1:=by exact_mod_cast det
  have next : ((q:ℝ)*c-(p:ℝ)*d)=1:=by rw [ps,qs];nlinarith only [det']
  have l : (p:ℝ)/q≤x:=by apply (div_le_iff₀ qr).mpr;rw [qs,ps];nlinarith only [bot]
  have u : x<((p:ℝ)+c)/(q+d):=by
    apply (lt_div_iff₀ (add_pos qr dr)).mpr
    rw [qs,ps];nlinarith only [top]
  have base : (a:ℝ)/b≤(p:ℝ)/q:=by
    apply (div_le_div_iff₀ br qr).mpr
    rw [qs,ps];nlinarith only [congrArg ((k:ℝ)*·) det',Nat.cast_nonneg (α:=ℝ) k]
  have width : ((p:ℝ)+c)/(q+d)-(p:ℝ)/q=1/(q*(q+d):ℝ):=by
    field_simp;linarith only [next]
  refine ⟨p,q,qp,base,lt_of_le_of_ne l (not_nat_ratio irr p q).symm,?_⟩
  calc
    x-(p:ℝ)/q < ((p:ℝ)+c)/(q+d)-(p:ℝ)/q := sub_lt_sub_right u _
    _ = 1/(q*(q+d):ℝ) := width
    _ ≤ 1/(q:ℝ)^2 := by rw [pow_two];gcongr;linarith

theorem approximate_left {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (irr : Irrational x) {δ : ℝ} (small : 0<δ) :
    ∃ p q : ℕ, 0<q ∧ x-δ<(p:ℝ)/q ∧ (p:ℝ)/q<x ∧ x-(p:ℝ)/q<1/(q:ℝ)^2 := by
  obtain ⟨n,late⟩:=exists_nat_gt (1/δ)
  have width : 1/((n:ℝ)+1)<δ:=by
    apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    have h:=(div_lt_iff₀ small).mp late
    nlinarith only [h,small]
  obtain ⟨i,hi,l,r,_,_⟩:=locate hf ⟨hx.1.le,hx.2.le⟩ n
  have lw : point n i<x:=lt_of_le_of_ne l (not_nat_ratio irr _ _).symm
  have rw' : x<point n (i+1):=lt_of_le_of_ne r (not_nat_ratio irr _ _)
  obtain ⟨p,q,qp,lo,up,close⟩:=approximate_farey (positive n i) (positive n (i+1)) (oriented n i hi) lw rw' irr
  have span:=(MinkowskiLocalSlopes.Mesh.Orbit.narrow n i hi).trans_lt width
  change point n i≤(p:ℝ)/q at lo
  exact ⟨p,q,qp,by linarith only [span,lo,r],up,close⟩

theorem approximate_right {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (irr : Irrational x) {δ : ℝ} (small : 0<δ) :
    ∃ p q : ℕ, 0<q ∧ x<(p:ℝ)/q ∧ (p:ℝ)/q<x+δ ∧ (p:ℝ)/q-x<1/(q:ℝ)^2 := by
  have ir : Irrational (1-x) := by simpa using irr.natCast_sub 1
  obtain ⟨p,q,qp,lo,hi,near⟩:=approximate_left hf (x:=1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ ir small
  have qr : 0<(q:ℝ):=by exact_mod_cast qp
  have le : p≤q:=by exact_mod_cast (div_le_one qr).mp (by linarith only [hi,hx.1] : (p:ℝ)/q≤1)
  have eq : ((q-p:ℕ):ℝ)/q=1-(p:ℝ)/q:=by rw [Nat.cast_sub le];field_simp
  exact ⟨q-p,q,qp,by rw [eq];linarith,by rw [eq];linarith,by rw [eq];linarith only [near]⟩
#print axioms approximate_left
#print axioms approximate_right
end MinkowskiSeparation

