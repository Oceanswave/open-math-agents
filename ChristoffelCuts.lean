import FareyForbiddenProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel

theorem affine_sign {m H A B s:ℤ} (mp:0 < m) (hp:0 < H) (sp:0≤ s) (sh:s < H)
    (id:m*A=H*B+s) : 0≤ A ↔ 0≤ B := by
  constructor
  · intro a
    by_contra! neg
    have cap:B≤ -1:=by omega
    have v:=mul_le_mul_of_nonneg_left cap hp.le
    have u:=mul_nonneg mp.le a
    linarith only [v,u,id,sh]
  · intro b
    apply nonneg_of_mul_nonneg_right _ mp
    rw [id];exact add_nonneg (mul_nonneg hp.le b) sp

def count (k M h:ℤ):ℤ := h*k/M

theorem left_cut {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hn:0≤ h) (hl:h < m+n) (j:ℤ) :
    j*(m+n)≤ h*(a+b) ↔ j*n≤ h*b := by
  have id:n*(h*(a+b)-j*(m+n))=(m+n)*(h*b-j*n)+h:=by linear_combination h*det
  have eq:=affine_sign np (show 0 < m+n by omega) hn hl id
  omega


theorem upper_cut {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hp:0 < h) (hl:h≤ m+n) (j:ℤ) :
    j*(m+n)≤ h*(a+b) ↔ j*m < h*a := by
  have id:m*(h*(a+b)-j*(m+n))=(m+n)*(h*a-j*m-1)+(m+n-h):=by linear_combination -h*det
  have eq:=affine_sign mp (show 0 < m+n by omega) (show 0≤ m+n-h by omega) (show m+n-h < m+n by omega) id
  omega

theorem right_cut {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {r:ℤ} (rp:0≤ r) (rm:r≤ m) (j:ℤ) :
    (b+j)*(m+n)≤(n+r)*(a+b) ↔ j*m≤ r*a := by
  have id:m*((n+r)*(a+b)-(b+j)*(m+n))=(m+n)*(r*a-j*m)+(m-r):=by linear_combination (m-r)*det
  have eq:=affine_sign mp (show 0 < m+n by omega) (show 0≤ m-r by omega) (show m-r < m+n by omega) id
  omega

theorem prefix_lower {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hn:0≤ h) (hl:h < m+n) : count (a+b) (m+n) h=count b n h := by
  have cuts (j:ℤ) : j≤ count (a+b) (m+n) h ↔ j≤ count b n h:=by
    unfold count
    rw [Int.le_ediv_iff_mul_le (show 0 < m+n by omega),Int.le_ediv_iff_mul_le np]
    exact left_cut det mp np hn hl j
  exact le_antisymm ((cuts _).mp le_rfl) ((cuts _).mpr le_rfl)

theorem prefix_upper {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hp:0 < h) (hl:h≤ m+n) : count (a+b) (m+n) h=(h*a-1)/m := by
  have cuts (j:ℤ) : j≤ count (a+b) (m+n) h ↔ j≤(h*a-1)/m:=by
    unfold count
    rw [Int.le_ediv_iff_mul_le (show 0 < m+n by omega),Int.le_ediv_iff_mul_le mp]
    have z:=upper_cut det mp np hp hl j;omega
  exact le_antisymm ((cuts _).mp le_rfl) ((cuts _).mpr le_rfl)

theorem prefix_right {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {r:ℤ} (rp:0≤ r) (rm:r≤ m) : count (a+b) (m+n) (n+r)=b+count a m r := by
  have cuts (j:ℤ) : b+j≤ count (a+b) (m+n) (n+r) ↔ j≤ count a m r:=by
    unfold count
    rw [Int.le_ediv_iff_mul_le (show 0 < m+n by omega),Int.le_ediv_iff_mul_le mp]
    exact right_cut det mp np rp rm j
  have i:count (a+b) (m+n) (n+r)-b≤ count a m r:=(cuts _).mp (by omega)
  have j:=(cuts (count a m r)).mpr le_rfl
  omega

theorem irrational_cut {α:ℝ} {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    (up:(m:ℝ)*α < a) (down:(b:ℝ) < n*α) {h:ℤ} (hp:0 < h) (hl:h < m+n) :
    ⌊(h:ℝ)*α⌋=count (a+b) (m+n) h := by
  let j:=count (a+b) (m+n) h
  have jcut:j*(m+n)≤ h*(a+b):=(Int.le_ediv_iff_mul_le (show 0 < m+n by omega)).mp (le_rfl (a:=j))
  have next:¬(j+1)*(m+n)≤ h*(a+b):=by
    intro v
    have g:j+1≤ j:=(Int.le_ediv_iff_mul_le (show 0 < m+n by omega)).mpr v
    omega
  have l:=(left_cut det mp np hp.le hl j).mp jcut
  have u:=(mt (upper_cut det mp np hp hl.le (j+1)).mpr next)
  have u':h*a≤(j+1)*m:=by omega
  have left:(j:ℝ)*n≤ h*b:=by exact_mod_cast l
  have right:(h:ℝ)*a≤(j+1)*m:=by exact_mod_cast u'
  have hr:0 < (h:ℝ):=by exact_mod_cast hp
  have nr:0 < (n:ℝ):=by exact_mod_cast np
  have mr:0 < (m:ℝ):=by exact_mod_cast mp
  have lower:=left.trans_lt (mul_lt_mul_of_pos_left down hr)
  have upper:=(mul_lt_mul_of_pos_left up hr).trans_le right
  apply Int.floor_eq_iff.mpr
  change (j:ℝ)≤ h*α ∧ (h:ℝ)*α< j+1
  constructor
  · apply le_of_lt ((mul_lt_mul_iff_left₀ nr).mp _)
    nlinarith only [lower]
  · apply (mul_lt_mul_iff_left₀ mr).mp
    nlinarith only [upper]

#print axioms prefix_lower
#print axioms prefix_right
#print axioms irrational_cut
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel

