import ShiftedTree
namespace MinkowskiProjective.Shifted
open Set OMA.S_oeis_a048820 MinkowskiSeparation MinkowskiLocalSlopes.Mesh
noncomputable def nearCells (k:ℕ):Finset ℕ :=
  layer (1/(256:ℝ)^k) k ∪ layer 0 k ∪ layer (-(1/(256:ℝ)^k)) k

theorem near_card (k:ℕ) : (nearCells k).card≤3*64^k:=by
  unfold nearCells
  have p:=layer_card (1/(256:ℝ)^k) k
  have z:=layer_card 0 k
  have n:=layer_card (-(1/(256:ℝ)^k)) k
  have a:=Finset.card_union_le (layer (1/(256:ℝ)^k) k) (layer 0 k)
  have b:=Finset.card_union_le (layer (1/(256:ℝ)^k) k ∪ layer 0 k) (layer (-(1/(256:ℝ)^k)) k)
  omega

theorem near_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (k:ℕ) (gap:|f x-x|≤1/(256:ℝ)^k) :
    ∃ i ∈ nearCells k, (i : ℝ) - 1 ≤ (256 : ℝ)^k * x ∧ (256 : ℝ)^k * x ≤ (i : ℝ) + 2 := by
  classical
  let M:ℝ:=256^k
  have pos:0<M:=by dsimp [M];positivity
  have d:M*(1/M)=1:=by field_simp
  have scale:(2:ℝ)^(8*k)=M:=by rw [pow_mul];norm_num [M]
  obtain ⟨i,hi,a,b,lo,up⟩:=locate hf hx (8*k)
  rw [scale] at lo up
  have bp:0<((vertex (8*k) i).2:ℝ):=by exact_mod_cast positive (8*k) i
  have dp:0<((vertex (8*k) (i+1)).2:ℝ):=by exact_mod_cast positive (8*k) (i+1)
  have left:((vertex (8*k) i).1:ℝ)≤x*(vertex (8*k) i).2:=(div_le_iff₀ bp).mp a
  have right:x*(vertex (8*k) (i+1)).2≤(vertex (8*k) (i+1)).1:=(le_div_iff₀ dp).mp b
  have dist:=abs_le.mp gap
  have low:(i:ℝ)-1≤M*x:=by
    have z:=mul_le_mul_of_nonneg_left dist.2 pos.le
    change M*(f x-x)≤M*(1/M) at z
    linarith only [lo,z,d]
  have high:M*x≤ (i:ℝ) +2:=by
    have z:=mul_le_mul_of_nonneg_left dist.1 pos.le
    change M*(-(1/M))≤M*(f x-x) at z
    linarith only [up,z,d]
  have mem (h:ℝ) (l:(i:ℝ)≤M*(x+h)) (r:M*(x+h)≤ (i:ℝ) +1) : i∈layer h k:=by
    apply mem_layer hi
    refine ⟨left,right,?_,?_⟩
    all_goals simp only [mesh,Nat.cast_pow,Nat.cast_ofNat,scale];assumption
  refine ⟨i,?_,low,high⟩
  unfold nearCells
  by_cases l:M*x < (i:ℝ)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem (1/M)
      (by linarith only [low,d]) (by linarith only [l,d])))
  by_cases r:(i:ℝ)+1<M*x
  · exact Finset.mem_union_right _ (mem (-(1/M))
      (by linarith only [r,d]) (by linarith only [high,d]))
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem 0
    (by simpa using le_of_not_gt l) (by simpa using le_of_not_gt r)))
#print axioms near_cover
#print axioms near_card
end MinkowskiProjective.Shifted

