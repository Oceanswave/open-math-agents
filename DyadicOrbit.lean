import DyadicMesh
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)

theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))

theorem coarsest {a b : ℝ} (ha : 0<a) (hb : b<1) (ab : a<b) :
    ∃ m k : ℕ, k%2=1 ∧ (k:ℝ)-1≤2^m*a ∧ 2^m*a<k ∧ (k:ℝ)<2^m*b ∧ 2^m*b≤k+1 := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, (2:ℝ)^n*a<k ∧ (k:ℝ)<2^n*b
  have ex : ∃ n : ℕ,P n := by
    obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (2/(b-a)) (show (1:ℝ)<2 by norm_num)
    have span:=(div_lt_iff₀ (sub_pos.mpr ab)).mp h
    have nn : 0≤(2:ℝ)^n*a := by positivity
    refine ⟨n,⌊(2:ℝ)^n*a⌋₊+1,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2:ℝ)^n*a)
    · push_cast
      linarith [Nat.floor_le nn]
  have nonzero : Nat.find ex≠0 := by
    intro z
    obtain ⟨k,h₁,h₂⟩ := z ▸ Nat.find_spec ex
    simp only [pow_zero,one_mul] at h₁ h₂
    have lo : (0:ℝ)<k := lt_trans ha h₁
    have hi : (k:ℝ)<1 := lt_trans h₂ hb
    have lo' : 0<k := by exact_mod_cast lo
    have hi' : k<1 := by exact_mod_cast hi
    omega
  let u:=Nat.find ex-1
  have suc : u+1=Nat.find ex := by dsimp [u];omega
  have prev : ¬P u := Nat.find_min ex (by omega)
  obtain ⟨k,kl,kr⟩:=Nat.find_spec ex
  rw [←suc,pow_succ] at kl kr
  have odd : k%2=1 := by
    by_contra! h
    have same : 2*(k/2)=k := by omega
    have eq : (2:ℝ)*(k/2:ℕ)=k := by exact_mod_cast same
    apply prev
    exact ⟨k/2,by linarith,by linarith⟩
  have natEq : 2*(k/2)+1=k := by omega
  have eq : (2:ℝ)*(k/2:ℕ)+1=k := by exact_mod_cast natEq
  refine ⟨u+1,k,odd,?_,?_,?_,?_⟩ <;> rw [pow_succ]
  · by_contra! fail
    exact prev ⟨k/2,by linarith,by linarith⟩
  · exact kl
  · exact kr
  · by_contra! fail
    apply prev
    refine ⟨k/2+1,?_,?_⟩ <;> push_cast <;> linarith

theorem trapped {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : 0<a) (hb : b<1) (ab : a<b) (fa : f a=a) (fb : f b=b) :
    ∃ m k : ℕ, k%2=1 ∧ a<(k:ℝ)/2^m ∧ (k:ℝ)/2^m<b ∧
      ∀ i : ℕ, |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|≤1/2^m := by
  obtain ⟨m,k,odd,bl,kl,kr,br⟩:=coarsest ha hb ab
  have pos : (0:ℝ)<2^m := by positivity
  have ar : a<(k:ℝ)/2^m := (lt_div_iff₀ pos).mpr (by linarith)
  have rb : (k:ℝ)/2^m<b := (div_lt_iff₀ pos).mpr (by linarith)
  have maps : MapsTo f (Icc a b) (Icc a b) := by
    intro x hx
    have inside_ : Icc a b ⊆ Icc (0:ℝ) 1 := fun _ he=>⟨ha.le.trans he.1,he.2.trans hb.le⟩
    have left:=increasing hf (inside_ ⟨le_rfl,ab.le⟩) (inside_ hx) hx.1
    have right:=increasing hf (inside_ hx) (inside_ ⟨ab.le,le_rfl⟩) hx.2
    exact ⟨fa ▸ left,fb ▸ right⟩
  refine ⟨m,k,odd,ar,rb,fun i=>?_⟩
  have inside_:=maps.iterate i (show (k:ℝ)/2^m∈Icc a b from ⟨ar.le,rb.le⟩)
  obtain ⟨lo,hi⟩:=inside_
  have lower : ((k:ℝ)-1)/2^m≤a := (div_le_iff₀ pos).mpr (by linarith)
  have upper : b≤((k:ℝ)+1)/2^m := (le_div_iff₀ pos).mpr (by linarith)
  rw [sub_div] at lower
  rw [add_div] at upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh.Orbit

