import NormalEndpointGrowth
import DyadicOrbit
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set OMA.S_oeis_a048820

private theorem short_width {n m i:ℕ} (hi:i < 2^n) (bound:4*2^m < area n i):
    point n (i+1)-point n i < 1/(4*(2:ℝ)^m):=by
  rw [width n i hi]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast bound

private theorem span {n m i j:ℕ} (ij:i ≤ j) (near:j ≤ i+2) (jb:j < 2^n)
    (all:∀ a:ℕ,i ≤ a → a ≤ j → 4*2^m < area n a):
    point n (j+1)-point n i ≤ 1/(2:ℝ)^m:=by
  have pp:0 < (2:ℝ)^m:=by positivity
  have frac:1/(4*(2:ℝ)^m)=(1/(2:ℝ)^m)/4:=by field_simp
  have pos:0 < 1/(2:ℝ)^m:=by positivity
  have step (a:ℕ) (lo:i ≤ a) (hi:a ≤ j):point n (a+1)-point n a < (1/(2:ℝ)^m)/4:=by
    rw [←frac];exact short_width (hi.trans_lt jb) (all a lo hi)
  have w0:=step i le_rfl ij
  rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with eq|eq|eq
  · subst j;linarith only [w0,pos]
  · subst j;have w1:=step (i+1) (by omega) le_rfl;linarith only [w0,w1,pos]
  · subst j;have w1:=step (i+1) (by omega) (by omega);have w2:=step (i+2) (by omega) le_rfl
    linarith only [w0,w1,w2,pos]

theorem inverse_modulus {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0 ≤ f x) (yu:f x < 1) (normal:SimplyNormal64 (f x)):
    ∃ N:ℕ,∀ n≥N,∀ t∈Icc (0:ℝ) 1,|f t-f x| ≤ 1/(2:ℝ)^n →
      |t-x| ≤ 1/(2:ℝ)^(n+n/100):=by
  obtain ⟨N,good⟩:=normal_neighbor_area normal yp yu
  refine ⟨N,?_⟩
  intro n late t ht close
  let A:=(2:ℝ)^n
  have ap:0 < A:=by dsimp [A];positivity
  have fgap:|A*f t-A*f x| ≤ 1:=by
    rw [←mul_sub,abs_mul,abs_of_pos ap]
    have raw:=(le_div_iff₀ ap).mp close
    linarith only [raw]
  obtain ⟨i,ib,xi,ix,l,r⟩:=locate hf hx n
  obtain ⟨j,jb,tj,jt,u,v⟩:=locate hf ht n
  have L:=Nat.floor_le (mul_nonneg ap.le yp)
  have R:=Nat.lt_floor_add_one (A*f x)
  change ((indexAt (f x) n):ℝ) ≤ A*f x at L
  change A*f x < (indexAt (f x) n:ℝ)+1 at R
  change (i:ℝ) ≤ A*f x at l
  change A*f x ≤ (i:ℝ)+1 at r
  change (j:ℝ) ≤ A*f t at u
  change A*f t ≤ (j:ℝ)+1 at v
  obtain ⟨neg,pos⟩:=abs_le.mp fgap
  have ji:j ≤ i+2:=by exact_mod_cast (show (j:ℝ) ≤ i+2 by linarith only [r,u,pos])
  have ij:i ≤ j+2:=by exact_mod_cast (show (i:ℝ) ≤ j+2 by linarith only [l,v,neg])
  have nearL:i ≤ indexAt (f x) n+1:=by exact_mod_cast (show (i:ℝ) ≤ (indexAt (f x) n:ℝ)+1 by linarith only [l,R])
  have nearR:indexAt (f x) n ≤ i+1:=by exact_mod_cast (show (indexAt (f x) n:ℝ) ≤ i+1 by linarith only [L,r])
  have all (a:ℕ) (low:min i j ≤ a) (high:a ≤ max i j):4*2^(n+n/100) < area n a:=by
    apply good n late a (high.trans_lt (max_lt ib jb)) <;> omega
  have order (k m:ℕ) (km:k ≤ m) (mb:m ≤ 2^n):point n k ≤ point n m:=by
    induction m, km using Nat.le_induction with
    | base=>rfl
    | succ m _ ih=>
      have w:=width n m (by omega)
      apply (ih (by omega)).trans
      have p:0 ≤ 1/((vertex n m).2*(vertex n (m+1)).2:ℝ):=by positivity
      linarith only [w,p]
  have length:=span (min_le_max (a:=i) (b:=j)) (show max i j ≤ min i j+2 by omega) (max_lt ib jb) all
  have lx:point n (min i j) ≤ x:=(order _ _ (min_le_left ..) ib.le).trans xi
  have lt:point n (min i j) ≤ t:=(order _ _ (min_le_right ..) jb.le).trans tj
  have ux:x ≤ point n (max i j+1):=ix.trans (order _ _ (by omega) (by omega))
  have ut:t ≤ point n (max i j+1):=jt.trans (order _ _ (by omega) (by omega))
  exact abs_le.mpr ⟨by linarith only [length,lx,lt,ux,ut],by linarith only [length,lx,lt,ux,ut]⟩
#print axioms inverse_modulus
end MinkowskiLocalSlopes.Mesh.Blocks

