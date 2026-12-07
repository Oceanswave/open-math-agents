import SignedBisection
import FareyHeightSeparation
import NontrivialFixedIrrational
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

theorem product_large (n:ℕ):2^(16+n) ≤ (path n).b*(path n).d:=by
  obtain ⟨eq,hi⟩:=shape n
  let s:=path n
  have det:s.b*s.c=s.a*s.d+1:=by
    have e:=oriented (16+n) s.j hi
    simpa only [show mesh (16+n) s.j=s from eq.symm] using (show (mesh (16+n) s.j).b*(mesh (16+n) s.j).c=(mesh (16+n) s.j).a*(mesh (16+n) s.j).d+1 from e)
  have scale:s.m=2^(16+n):=congrArg Box.m eq
  obtain ⟨L,R⟩:=signs n
  change s.j*s.b ≤ s.m*s.a at L
  change s.m*s.c ≤ (s.j+1)*s.d at R
  rw [←scale]
  change s.m ≤ s.b*s.d
  nlinarith only [Nat.mul_le_mul_right s.d L,Nat.mul_le_mul_right s.b R,congrArg (s.m*·) det]

private theorem high_min {n i q:ℕ} (hi:i < 2^n) (under:2^n ≤ (mesh n i).b*(mesh n i).d)
    (size:(n+1)*q^2 < 2^n):q < min (mesh n i).b (mesh n i).d:=by
  let s:=mesh n i
  obtain ⟨l,r⟩:=ratio n i hi
  change s.d ≤ (n+1)*s.b at l
  change s.b ≤ (n+1)*s.d at r
  change 2^n ≤ s.b*s.d at under
  apply lt_min
  · by_contra! small
    have h:s.d ≤ (n+1)*q:=l.trans (Nat.mul_le_mul_left _ small)
    have b:=Nat.mul_le_mul small h
    nlinarith only [b,size,under]
  · by_contra! small
    have h:s.b ≤ (n+1)*q:=r.trans (Nat.mul_le_mul_left _ small)
    have b:=Nat.mul_le_mul h small
    nlinarith only [b,size,under]

theorem dyadic_height {q e:ℕ} (fit:q < 2^e):
    let m:=16+2*e+Nat.log 2 (e+1)
    (m+1)*q^2 < 2^m:=by
  let L:=Nat.log 2 (e+1)
  let m:=16+2*e+L
  have up:e+1 < 2^(L+1):=Nat.lt_pow_succ_log_self (by decide) (e+1)
  have ll:L ≤ e+1:=Nat.log_le_self .. 
  rw [pow_succ] at up
  have pp:0<(2:ℕ)^L:=by positivity
  have bound:m+1 ≤ 2^16*2^L:=by dsimp [m];norm_num;omega
  have grow:q^2 < (2^e)^2:=Nat.pow_lt_pow_left fit (by decide)
  calc
    (m+1)*q^2 < (m+1)*(2^e)^2:=Nat.mul_lt_mul_of_pos_left grow (by omega)
    _ ≤ (2^16*2^L)*(2^e)^2:=Nat.mul_le_mul_right _ bound
    _ = 2^m:=by dsimp [m];rw [pow_add,pow_add,Nat.mul_comm 2 e,pow_mul];ring

private theorem within {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fixed:f x=x)
    (n:ℕ) (hit:x∈bracket n):insideFarey (path n) x:=by
  let m:=16+n
  let i:=(path n).j
  have lower:=unit (seed n hit)
  have dom:x∈Icc (0:ℝ) 1:=⟨lower.1.le,by linarith [lower.2]⟩
  obtain ⟨j,hj,lo,hi,L,R⟩:=locate hf dom m
  rw [fixed] at L R
  obtain ⟨a,b⟩:=mem_cell.mp hit
  change (i:ℝ) ≤ (2:ℝ)^m*x at a
  change (2:ℝ)^m*x ≤ (i:ℝ)+1 at b
  have exact_index:j=i:=by
    by_cases left:j < i
    · have lt:(j:ℝ)+1 ≤ i:=by exact_mod_cast (show j+1 ≤ i by omega)
      exfalso
      apply Orbit.no_left_dyadic hf lower fixed m i
      apply (eq_div_iff (by positivity : (2:ℝ)^m≠0)).mpr
      rw [mul_comm];linarith only [R,lt,a]
    · by_contra ne
      have lt:(i:ℝ)+1 ≤ j:=by exact_mod_cast (show i+1 ≤ j by omega)
      apply Orbit.no_left_dyadic hf lower fixed m (i+1)
      apply (eq_div_iff (by positivity : (2:ℝ)^m≠0)).mpr
      rw [mul_comm,Nat.cast_add,Nat.cast_one];linarith only [L,lt,b]
  rw [exact_index] at lo hi
  rw [(shape n).1]
  exact ⟨(div_le_iff₀ (by exact_mod_cast positive m i : (0:ℝ)<(vertex m i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive m (i+1) : (0:ℝ)<(vertex m (i+1)).2)).mp hi⟩

theorem canonical_separation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fixed:f x=x)
    (path_x:∀ n,x∈bracket n) (p q e:ℕ) (qp:0<q) (height:q < 2^e) :
    1/(((17+2*e+Nat.log 2 (e+1):ℕ):ℝ)*q^2) ≤ |x-(p:ℝ)/q|:=by
  let n:=2*e+Nat.log 2 (e+1)
  let i:=(path n).j
  have eq:path n=mesh (16+n) i:=(shape n).1
  have sign:=product_large n
  rw [eq] at sign
  have size:(16+n+1)*q^2 < 2^(16+n):=by simpa only [n,Nat.add_assoc] using dyadic_height height
  have small:=high_min (shape n).2 sign size
  have inside:=within hf fixed n (path_x n)
  rw [eq] at inside
  have ub:=height_separates (p:=p) (shape n).2 qp small inside
  have scale:17+2*e+Nat.log 2 (e+1)=16+n+1:=by dsimp [n];omega
  rw [scale]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  push_cast at ub
  linarith only [mul_comm |x-(p:ℝ)/q| (((16:ℝ)+n+1)*q^2),ub]
#print axioms canonical_separation
end MinkowskiSeparation.Bisection

