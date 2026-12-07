import DivisorBand
import Directions
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

def vec (z i:ℕ) : ℕ×ℕ := ((z >>> (64+112*i))%2^56,(z >>> (120+112*i))%2^56)
def den (u:RootData) := u.p^3
def guard (D:ℕ) (v:ℕ×ℕ) :=
  decide (0<v.1 ∧ 0<v.2 ∧ H*(v.1+v.2)<D^3 ∧ v.1.Coprime v.2) &&
  (H<v.1 || H<v.2 || N≤v.1^4+v.2^4 || v.1=v.2 ||
    ((v.1^4+v.2^4)/D^3).sqrt^2≠(v.1^4+v.2^4)/D^3)
def directions (a d:RootData) (z:ℕ) :=
  let m:=den a
  let n:=den d
  let c:=m*(z%2^64)
  let vs:=(List.range 4).map (vec z)
  goodCoeff m n c && decide (a.p≠2 ∧ d.p≠2 ∧ m∣a.lift^4+1 ∧ n∣d.lift^4+1) &&
    vs.all (guard (a.p*d.p)) && (fusion m n c a.rs d.rs).all (fun t=>vs.any (parallel (m*n) t))

private theorem clash {D a c x y k t:ℕ} (test:guard D (a,c)=true)
    (xp:0<x) (yp:0<y) (xh:x≤H) (yh:y≤H) (co:x.Coprime y) (ne:x≠y)
    (eq:x^4+y^4=D^3*k^2) (cap:x^4+y^4<N) (line:x ≡ t*y [MOD D^3])
    (aligned:onLine (D^3) t a c=true) : False := by
  obtain ⟨g,good⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨ap,_,short,ac⟩:=of_decide_eq_true g
  obtain ⟨ax,cy⟩:=normalized ap xp co (collinear ap yp short xh yh line aligned)
  simp only [ac.gcd_eq_one,Nat.div_one] at ax cy
  subst a;subst c
  have pos : 0<D^3:=by omega
  have val : (x^4+y^4)/D^3=k^2:=by rw [eq,Nat.mul_div_cancel_left _ pos]
  simp [xh.not_gt,yh.not_gt,cap.not_ge,ne,val,Nat.sqrt_eq] at good

theorem directions_sound {a d:RootData} {z:ℕ} (ap:a.p.Prime) (dp:d.p.Prime)
    (pass:directions a d z=true) : Excludes (a.p*d.p) (a.p*d.p) := by
  simp only [directions,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨coeff,⟨an,dn,ar,dr⟩⟩,valid⟩,tested⟩:=pass
  have cover:=fusion_covers coeff (a.cover (decide_eq_true ⟨ap,an,ar⟩)) (d.cover (decide_eq_true ⟨dp,dn,dr⟩))
  intro b k x y bound dv xp xy yh co eq cap
  have bp : 0<b:=by
    by_contra! h
    rw [show b=0 by omega] at eq
    simp at eq
    omega
  have same : b=a.p*d.p:=le_antisymm bound (Nat.le_of_dvd bp dv)
  subst b
  have ppos:=Nat.mul_pos ap.pos dp.pos
  have div : (a.p*d.p)^3∣x^4+y^4:=eq ▸ dvd_mul_right _ _
  obtain ⟨t,lt,root,line⟩:=PowerfulLattice.fourth_root_slope (pow_pos ppos 3) co div
  rw [Nat.mul_pow] at lt root
  have member:=cover t root
  rw [Nat.mod_eq_of_lt (show t<den a*den d from lt)] at member
  obtain ⟨v,hv,par⟩:=List.any_eq_true.mp (List.all_eq_true.mp tested t member)
  have g:=List.all_eq_true.mp valid v hv
  rcases v with ⟨u,w⟩
  change (onLine (a.p^3*d.p^3) t u w || onLine (a.p^3*d.p^3) t w u) = true at par
  rw [←Nat.mul_pow] at par
  rcases Bool.or_eq_true_iff.mp par with s|s
  · exact clash g xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
  · have flip : guard (a.p*d.p) (w,u)=true:=by
      simpa only [guard,Nat.add_comm,and_assoc,and_left_comm,and_comm,Nat.coprime_comm,
        eq_comm,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm] using g
    exact clash flip xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
end PowerfulEuclid.PrimeFactorBound.ShortPairs

