import RationalShadow
import CenterGrowth
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh

def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)

private theorem one_gap {s:Box} {x:ℝ} {p q L:ℕ} (qp:0<q) (det:s.b*s.c=s.a*s.d+1)
    (cap:q < min s.b s.d) (boundB:s.b ≤ L) (boundD:s.d ≤ L) (h:insideFarey s x) :
    1 ≤ (L:ℝ)*q*|x-(p:ℝ)/q|:=by
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have qpR:(p:ℝ)/q*q=p:=div_mul_cancel₀ _ qr.ne'
  have first:¬(s.a*q ≤ s.b*p ∧ p*s.d ≤ s.c*q):=by
    rintro ⟨l,r⟩
    exact (not_le_of_gt cap) (Shadow.closed_den det qp l r)
  have gap {v:ℕ} (bound:v ≤ L) (one:1 ≤ (v:ℝ)*q*|x-(p:ℝ)/q|) :
      1 ≤ (L:ℝ)*q*|x-(p:ℝ)/q|:=by
    apply one.trans
    gcongr
  by_cases low:s.b*p < s.a*q
  · apply gap boundB
    have delta:(s.b:ℝ)*p+1 ≤ (s.a:ℝ)*q:=by exact_mod_cast (show s.b*p+1 ≤ s.a*q from low)
    have mx:=mul_le_mul_of_nonneg_right h.1 qr.le
    have ab:=mul_le_mul_of_nonneg_left (le_abs_self (x-(p:ℝ)/q)) (show 0 ≤ (s.b:ℝ)*q by positivity)
    nlinarith only [delta,mx,ab,congrArg (fun z:ℝ=>z*s.b) qpR]
  · apply gap boundD
    have high:s.c*q<p*s.d:=lt_of_not_ge (fun k=>first ⟨le_of_not_gt low,k⟩)
    have delta:(s.c:ℝ)*q+1 ≤ (p:ℝ)*s.d:=by exact_mod_cast (show s.c*q+1 ≤ p*s.d from high)
    have mx:=mul_le_mul_of_nonneg_right h.2 qr.le
    have ab:=mul_le_mul_of_nonneg_left (neg_le_abs (x-(p:ℝ)/q)) (show 0 ≤ (s.d:ℝ)*q by positivity)
    nlinarith only [delta,mx,ab,congrArg (fun z:ℝ=>z*s.d) qpR]

theorem height_separates {n i p q:ℕ} {x:ℝ} (hi:i<2^n) (qp:0<q)
    (cap:q < min (mesh n i).b (mesh n i).d) (inside:insideFarey (mesh n i) x) :
    1 ≤ ((n:ℝ)+1)*q^2*|x-(p:ℝ)/q|:=by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using hi
    subst i;change q < min 1 1 at cap;omega
  | succ n ih=>
    let j:=i/2
    let s:=mesh n j
    let t:=mesh (n+1) i
    have ji:j<2^n:=by dsimp [j];rw [pow_succ] at hi;omega
    have child:t=s.left ∨ t=s.right:=by
      by_cases even:i%2=0
      · have e:i=2*j:=by dsimp [j];omega
        exact Or.inl ((congrArg (mesh (n+1)) e).trans (mesh_left n j))
      · have e:i=2*j+1:=by dsimp [j];omega
        exact Or.inr ((congrArg (mesh (n+1)) e).trans (mesh_right n j))
    have ix:insideFarey t x:=inside
    by_cases past:q < min s.b s.d
    · have px:insideFarey s x:=by
        rcases child with same|same <;> rw [same] at ix <;>
          simp only [insideFarey,Box.left,Box.right,Nat.cast_add] at ix ⊢ <;>
          constructor <;> nlinarith only [ix.1,ix.2]
      apply (ih ji past px).trans
      push_cast
      gcongr <;> linarith
    · obtain ⟨lr,rl⟩:=ratio n j ji
      change s.d ≤ (n+1)*s.b at lr
      change s.b ≤ (n+1)*s.d at rl
      have bound:s.b+s.d ≤ (n+2)*q:=by
        rcases Nat.le_total s.b s.d with le|le
        · rw [min_eq_left le] at past
          exact (show s.b+s.d ≤ (n+2)*s.b by nlinarith only [lr]).trans (Nat.mul_le_mul_left _ (le_of_not_gt past))
        · rw [min_eq_right le] at past
          exact (show s.b+s.d ≤ (n+2)*s.d by nlinarith only [rl]).trans (Nat.mul_le_mul_left _ (le_of_not_gt past))
      have both:t.b ≤ (n+2)*q ∧ t.d ≤ (n+2)*q:=by
        rcases child with same|same <;> rw [same] <;> simp only [Box.left,Box.right] <;> omega
      have id:t.b*t.c=t.a*t.d+1:=oriented (n+1) i hi
      have z:=one_gap (p:=p) qp id cap both.1 both.2 ix
      push_cast at z ⊢
      convert z using 1 <;> ring
#print axioms height_separates
end MinkowskiSeparation.Bisection

