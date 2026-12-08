import DyadicSeedLocalization
import RationalOrbit
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def seedBoxes : ℕ → List Box
  | 0=>[mesh 0 0]
  | n+1=>((seedBoxes n).flatMap (fun s=>[s.left,s.right])).filter (fun s=>decide (seedHits s))

theorem left_track_parent {s : Box} {x : ℝ} (h : Track s.left x) : Track s x := by
  obtain ⟨a,c,l,r⟩:=h
  simp only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r
  exact ⟨a,by nlinarith only [a,c],by nlinarith only [l],by nlinarith only [r]⟩

theorem right_track_parent {s : Box} {x : ℝ} (h : Track s.right x) : Track s x := by
  obtain ⟨a,c,l,r⟩:=h
  simp only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r
  exact ⟨by nlinarith only [a,c],c,by nlinarith only [l],by nlinarith only [r]⟩

theorem track_in_boxes {x : ℝ} (win : x∈Ioo (5/12:ℝ) (3/7)) {n i : ℕ}
    (fit : i < 2^n) (track : Track (mesh n i) x) : mesh n i∈seedBoxes n := by
  induction n generalizing i with
  | zero=>have eq:i=0:=by simpa using fit
          simp [eq,seedBoxes]
  | succ n ih=>
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa using seed_hits_of_track track win⟩
    have k:i/2 < 2^n:=by rw [pow_succ] at fit;omega
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have e:mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [show i=2*(i/2) by omega];exact mesh_left .. 
      rw [e] at track ⊢
      exact List.mem_flatMap.mpr ⟨_,ih k (left_track_parent track),by simp⟩
    · have e:mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [show i=2*(i/2)+1 by omega];exact mesh_right .. 
      rw [e] at track ⊢
      exact List.mem_flatMap.mpr ⟨_,ih k (right_track_parent track),by simp⟩

def vertexCandidate (s : Box) (J : ℕ) : Prop := J%2=1 ∧ 5*s.m < 12*J ∧ 7*J < 3*s.m ∧
    s.a*s.m ≤ J*s.b ∧ J*s.d ≤ s.c*s.m
instance (s : Box) (j : ℕ) : Decidable (vertexCandidate s j):=by unfold vertexCandidate;infer_instance

def rowCandidates (n : ℕ) : List (ℕ×ℕ) := (seedBoxes n).flatMap (fun s=>
  (([s.j,s.j+1].filter (fun J=>decide (vertexCandidate s J))).map (fun j=>(n,j))))

theorem small_step_in_row {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N : ℕ} (odd : J%2=1)
    (win : (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7)) (near : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    (N,J)∈rowCandidates N := by
  have M:0 < (2:ℝ)^N:=by positivity
  have fit:J ≤ 2^N:=by exact_mod_cast (div_le_one M).mp (win.2.trans_le (by norm_num)).le
  obtain ⟨i,ok,track⟩:=dyadic_near_track hf fit le_rfl near
  let s:=mesh N i
  have m:s.m=2^N:=rfl
  have j:s.j=i:=rfl
  have Mp:0 < (s.m:ℝ):=by rw [m];positivity
  let y:ℝ:=(J:ℝ)/2^N
  have e:(s.m:ℝ)*y=J:=by rw [m];dsimp[y];push_cast;field_simp
  have t:Track s y:=track
  obtain ⟨a,c,l,r⟩:=t
  rw [e] at l r
  have il:s.j ≤ J:=by exact_mod_cast l
  have ir:J ≤ s.j+1:=by exact_mod_cast r
  have good:vertexCandidate s J:=by
    refine ⟨odd,?_,?_,?_,?_⟩
    · rw [m];exact_mod_cast (by linarith only [(div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) M).mp win.1] : (5:ℝ)*2^N < 12*J)
    · rw [m];exact_mod_cast (by linarith only [(div_lt_div_iff₀ M (by norm_num : (0:ℝ) < 7)).mp win.2] : (7:ℝ)*J < 3*2^N)
    · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a Mp.le,congrArg (fun k:ℝ=>k*s.b) e] : (s.a:ℝ)*s.m ≤ J*s.b)
    · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c Mp.le,congrArg (fun k:ℝ=>k*s.d) e] : (J:ℝ)*s.d ≤ s.c*s.m)
  refine List.mem_flatMap.mpr ⟨s,track_in_boxes win ok track,List.mem_map.mpr ⟨J,List.mem_filter.mpr ⟨?_,by simpa using good⟩,rfl⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def fiveReturns : List (ℕ×ℕ) := [(6,27),(10,431),(11,861),(15,13775),(17,55099)]

theorem early_table : (List.range 18).flatMap rowCandidates=fiveReturns := by decide +kernel

theorem early_step_list {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N : ℕ} (odd : J%2=1)
    (early : N < 18) (win : (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7)) (near : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    (N,J)∈fiveReturns := by
  rw [←early_table]
  exact List.mem_flatMap.mpr ⟨N,List.mem_range.mpr early,small_step_in_row hf odd win near⟩

#print axioms early_table
#print axioms early_step_list
end MinkowskiSeparation.CenterGrowth

