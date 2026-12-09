import FixedChordOscillation
import QuestionDerivativeGap
open private MinkowskiSeparation.FareySlopes.choose_child from QuestionDerivativeGap
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.ChordOscillation
open MinkowskiLocalSlopes.Mesh Bisection MixedGrowth MixedGrowth.Chords CenterGrowth OMA.S_oeis_a048820 Set

theorem cell_secant_bounds {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x l u δ:ℝ} (dom:x∈Icc (0:ℝ) 1)
    (local_:∀n i:ℕ,i≤2^n → |point n i-x|<δ →
      l*|point n i-x|≤|f (point n i)-f x| ∧ |f (point n i)-f x|≤u*|point n i-x|)
    {n i:ℕ} (sz:i<2^n) (L:point n i≤x) (R:x≤point n (i+1)) (small:1/((n:ℝ)+1)<δ):
    l*(mesh n i).m≤((mesh n i).b:ℝ)*(mesh n i).d ∧
    ((mesh n i).b:ℝ)*(mesh n i).d≤u*(mesh n i).m:=by
  let a:=point n i
  let b:=point n (i+1)
  have w:b-a<δ:=(MinkowskiLocalSlopes.Mesh.Orbit.narrow n i sz).trans_lt small
  have left:a≤x:=L
  have right:x≤b:=R
  have sa:|a-x|=x-a:=by rw [abs_of_nonpos (sub_nonpos.mpr left),neg_sub]
  have sb:|b-x|=b-x:=abs_of_nonneg (sub_nonneg.mpr right)
  have p:=local_ n i sz.le (show |a-x|<δ by rw [sa];linarith)
  have q:=local_ n (i+1) sz (show |b-x|<δ by rw [sb];linarith)
  obtain ⟨au,fa⟩:=mesh_value hf sz.le
  obtain ⟨bu,fb⟩:=mesh_value hf sz
  have F:f a≤f x:=Orbit.increasing hf au dom left
  have G:f x≤f b:=Orbit.increasing hf dom bu right
  change l*|a-x|≤|f a-f x| ∧ |f a-f x|≤u*|a-x| at p
  change l*|b-x|≤|f b-f x| ∧ |f b-f x|≤u*|b-x| at q
  rw [sa,abs_of_nonpos (sub_nonpos.mpr F)] at p
  rw [sb,abs_of_nonneg (sub_nonneg.mpr G)] at q
  have B:l*(b-a)≤f b-f a ∧ f b-f a≤u*(b-a):=by constructor <;> nlinarith only [p.1,p.2,q.1,q.2]
  let P:ℝ:=((mesh n i).b:ℝ)*(mesh n i).d
  have pp:0<P:=mul_pos (by exact_mod_cast positive n i) (by exact_mod_cast positive n (i+1))
  have dy:f b-f a=1/(2:ℝ)^n:=by dsimp only [a,b];rw [fa,fb];push_cast;ring
  have dx:b-a=1/P:=width n i sz
  rw [dy,dx,mul_one_div,mul_one_div,div_le_div_iff₀ pp (by positivity),div_le_div_iff₀ (by positivity) pp,one_mul] at B
  simpa only [mesh,Nat.cast_pow,Nat.cast_ofNat,P] using B

theorem rational_secant_band {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x l u δ:ℝ} (dom:x∈Icc (0:ℝ) 1) (dp:0<δ)
    (local_:∀n i:ℕ,i≤2^n → |point n i-x|<δ →
      l*|point n i-x|≤|f (point n i)-f x| ∧ |f (point n i)-f x|≤u*|point n i-x|):100*l≤27*u:=by
  by_contra! gap
  obtain ⟨N,small⟩:=exists_nat_one_div_lt dp
  have keep (k n i:ℕ) (late:N≤n) (sz:i<2^n) (L:point n i≤x) (R:x≤point n (i+1)):
      Survives (mesh n i).b (mesh n i).d (u*(mesh n i).m) k:=by
    induction k generalizing n i with
    | zero =>
      rw [Survives]
      obtain ⟨a,b⟩:=cell_secant_bounds hf dom local_ sz L R
        ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right late 1)).trans_lt small)
      have pos:0<((mesh n i).m:ℝ):=by simp [mesh]
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_right gap pos,a],b⟩
    | succ k ih =>
      rw [Survives]
      obtain ⟨a,b⟩:=cell_secant_bounds hf dom local_ sz L R
        ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right late 1)).trans_lt small)
      have pos:0<((mesh n i).m:ℝ):=by simp [mesh]
      refine ⟨⟨by nlinarith only [mul_lt_mul_of_pos_right gap pos,a],b⟩,?_⟩
      obtain ⟨j,hj,step,lj,rj⟩:=MinkowskiSeparation.FareySlopes.choose_child sz L R
      have child:=ih (n+1) j (by omega) hj lj rj
      rcases step with h|h
      · left;rw [h] at child
        simpa only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show u*(2*((mesh n i).m:ℝ))=2*(u*(mesh n i).m) by ring] using child
      · right;rw [h] at child
        simpa only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show u*(2*((mesh n i).m:ℝ))=2*(u*(mesh n i).m) by ring] using child
  obtain ⟨i,sz,L,R,_,_⟩:=locate hf dom N
  exact leaves_chord_band (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (keep 34 N i le_rfl sz L R)

theorem canonical_rational_steep {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (path_:∀n,x∈bracket n) {δ:ℝ} (dp:0<δ):
    ∃n i:ℕ,i≤2^n ∧ |point n i-x|<δ ∧ (37/10)*|point n i-x| < |f (point n i)-x|:=by
  by_contra! cap
  have half:=unit (seed 0 (path_ 0))
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  obtain ⟨N,near_⟩:=exists_nat_one_div_lt dp
  obtain ⟨k,_,h⟩:=canonical_steep_in_34 N
  let n:=16+(N+k)
  let i:=(path (N+k)).j
  obtain ⟨sz,L,R⟩:=fixed_bounds hf (seed 0 (path_ 0)) fx (path_ (N+k))
  have late:N≤n:=by dsimp [n];omega
  have small:1/((n:ℝ)+1)<δ:=(one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right late 1)).trans_lt near_
  have upper:((mesh n i).b:ℝ)*(mesh n i).d≤(37/10)*(mesh n i).m:=(cell_secant_bounds (l:=0) hf dom
    (fun v j fit d=>by rw [fx];exact ⟨by simpa only [zero_mul] using abs_nonneg (f (point v j)-x),cap v j fit d⟩) sz L R small).2
  have eq:path (N+k)=mesh n i:=(shape (N+k)).1
  rw [←eq] at upper
  have HH:(37:ℝ)*(path (N+k)).m<10*((path (N+k)).b:ℝ)*(path (N+k)).d:=by exact_mod_cast h
  linarith only [HH,upper]

#print axioms rational_secant_band
#print axioms canonical_rational_steep
end MinkowskiSeparation.ChordOscillation
