import ShiftedNearDiagonal
import RationalPacking
namespace MinkowskiProjective.Shifted
open Set OMA.S_oeis_a048820 MinkowskiProjective.Packing

private def indices (u i:ℕ) := Finset.Icc (u^2*i-u^2) (u^2*i+2*u^2)
private theorem indices_card (u i:ℕ) : (indices u i).card≤3*u^2+1:=by
  rw [indices,Nat.card_Icc];omega
private theorem inside_slot {x:ℚ} (nonneg:0≤x) {i u k:ℕ}
    (low:(i:ℝ)-1≤(256:ℝ)^k*x) (high:(256:ℝ)^k*x≤ (i:ℝ)+2) :
    slot (u^2*256^k) x ∈ indices u i:=by
  let L:=u^2*256^k
  have pos:(0:ℝ)≤x:=by exact_mod_cast nonneg
  have a:((slot L x):ℝ) ≤ L*(x:ℝ):=Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) pos)
  have b:(L:ℝ)*(x:ℝ)<slot L x+1:=Nat.lt_floor_add_one _
  have sc:(L:ℝ)=(u:ℝ)^2*256^k:=by dsimp [L];push_cast;ring
  rw [sc] at a b
  have l:=mul_le_mul_of_nonneg_left low (sq_nonneg (u:ℝ))
  have r:=mul_le_mul_of_nonneg_left high (sq_nonneg (u:ℝ))
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! fail
    change slot L x < u^2*i-u^2 at fail
    have ni:slot L x+u^2+1≤u^2*i:=by omega
    have nr:(slot L x:ℝ)+(u:ℝ)^2+1≤(u:ℝ)^2*i:=by exact_mod_cast ni
    nlinarith only [b,nr,l]
  · change slot L x ≤ u^2*i+2*u^2
    exact_mod_cast (show (slot L x:ℝ)≤(u:ℝ)^2*i+2*(u:ℝ)^2 by nlinarith only [a,r])

/-- A shell of denominators with 16^k ≤ q ≤ u·16^k contains at most
3(3u²+1)·64^k rationals whose displacement is at most the inverse square
of the shell's lower endpoint. -/
theorem sparse {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℚ) (u k:ℕ)
    (bounds:∀ x∈S,(x:ℝ)∈Icc (0:ℝ) 1 ∧ x.den≤u*16^k ∧ |f x-x|≤1/(256:ℝ)^k) :
    S.card≤3*(3*u^2+1)*64^k:=by
  classical
  let L:=u^2*256^k
  have mass:(u*16^k)*(u*16^k)≤L:=by
    dsimp [L]
    rw [show (256:ℕ)=16*16 by decide,mul_pow]
    exact le_of_eq (by ring)
  have card:(S.image (slot L)).card=S.card:=by
    apply image_card mass
    intro x hx
    obtain ⟨inside,size,_⟩:=bounds x hx
    exact ⟨by exact_mod_cast inside.1,size⟩
  have cover:S.image (slot L) ⊆ (nearCells k).biUnion (indices u):=by
    intro j hj
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨inside,_,gap⟩:=bounds x hx
    obtain ⟨i,hi,lo,up⟩:=near_cover hf inside k gap
    exact Finset.mem_biUnion.mpr ⟨i,hi,inside_slot (by exact_mod_cast inside.1) lo up⟩
  calc
    S.card = (S.image (slot L)).card:=card.symm
    _ ≤ ((nearCells k).biUnion (indices u)).card:=Finset.card_le_card cover
    _ ≤ (nearCells k).card*(3*u^2+1):=
      Finset.card_biUnion_le_card_mul _ _ _ (fun i _=>indices_card u i)
    _ ≤ (3*64^k)*(3*u^2+1):=Nat.mul_le_mul_right _ (near_card k)
    _ = _:=by ring

theorem shell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℚ) (k:ℕ)
    (bounds:∀ x∈S,(x:ℝ)∈Icc (0:ℝ) 1 ∧ 16^k≤x.den ∧ x.den≤16^(k+1) ∧
      |f x-x|≤1/(x.den:ℝ)^2) : S.card≤2307*64^k:=by
  apply sparse hf S 16 k
  intro x hx
  obtain ⟨inside,lo,hi,dist⟩:=bounds x hx
  have loR:(16:ℝ)^k≤x.den:=by exact_mod_cast lo
  have square:(256:ℝ)^k≤(x.den:ℝ)^2:=by
    rw [show (256:ℝ)=16^2 by norm_num,←pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) loR 2
  exact ⟨inside,by simpa [pow_succ'] using hi,dist.trans (one_div_le_one_div_of_le (by positivity) square)⟩
#print axioms shell
end MinkowskiProjective.Shifted

