import RotationConvergents
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
noncomputable def orbit (α β : ℝ) (i : ℕ) : ℝ := β+i*α
noncomputable def digit (α β : ℝ) (i : ℕ) : Bool := decide (⌊orbit α β (i+1)⌋=⌊orbit α β i⌋)
def hit (α β : ℝ) (q : ℕ) (p : ℤ) (i : ℕ) : Prop :=
    ⌊orbit α β i+err α q p⌋≠⌊orbit α β i⌋

theorem floor_shift (α β : ℝ) (q : ℕ) (p : ℤ) (i : ℕ) :
    ⌊orbit α β (i+q)⌋=⌊orbit α β i+err α q p⌋+p := by
  have eq:orbit α β (i+q)=(orbit α β i+err α q p)+p:=by
    unfold orbit err;push_cast;ring
  rw [eq,Int.floor_add_intCast]

theorem copy_block (α β : ℝ) (q : ℕ) (p : ℤ) (a L : ℕ)
    (free : ∀ i : ℕ, a ≤ i → i ≤ a+L → ¬hit α β q p i) :
    block (digit α β) a L=block (digit α β) (a+q) L := by
  classical
  induction L with
  | zero=>rfl
  | succ L ih=>
    have prev:=ih (fun i lo hi=>free i lo (by omega))
    have same (i : ℕ) (lo : a ≤ i) (hi : i ≤ a+(L+1)) :
        ⌊orbit α β (i+q)⌋=⌊orbit α β i⌋+p := by
      have z:=free i lo hi
      unfold hit at z
      rw [floor_shift α β q p i,not_not.mp z]
    have l:=same (a+L) (by omega) (by omega)
    have r:=same (a+L+1) (by omega) (by omega)
    have bits:digit α β (a+q+L)=digit α β (a+L):=by
      unfold digit
      rw [show a+q+L+1=(a+L+1)+q by omega,show a+q+L=(a+L)+q by omega,r,l]
      simp
    rw [block.eq_2,block.eq_2,prev,bits]

theorem upper_strip {x e : ℝ} (ep : 0 < e) (hit_ : ⌊x+e⌋≠⌊x⌋) :
    ∃ m : ℤ, -e ≤ x-m ∧ x-m < 0 := by
  refine ⟨⌊x⌋+1,?_,?_⟩
  · push_cast
    by_contra! low
    apply hit_
    exact Int.floor_eq_iff.mpr ⟨by linarith only [Int.floor_le x,ep],by linarith only [low]⟩
  · push_cast;linarith only [Int.lt_floor_add_one x]

theorem lower_strip {x e : ℝ} (en : e < 0) (hit_ : ⌊x+e⌋≠⌊x⌋) :
    ∃ m : ℤ, 0 ≤ x-m ∧ x-m < -e := by
  refine ⟨⌊x⌋,sub_nonneg.mpr (Int.floor_le _),?_⟩
  by_contra! hi
  apply hit_
  exact Int.floor_eq_iff.mpr ⟨by linarith only [hi],by linarith only [Int.lt_floor_add_one x,en]⟩

theorem strip_difference {x y e : ℝ} (en : e≠0) (hx : ⌊x+e⌋≠⌊x⌋) (hy : ⌊y+e⌋≠⌊y⌋) :
    ∃ m n : ℤ, |(x-m)-(y-n)| < |e| := by
  rcases lt_or_gt_of_ne en with neg|pos
  · obtain ⟨m,l,r⟩:=lower_strip neg hx
    obtain ⟨n,a,b⟩:=lower_strip neg hy
    refine ⟨m,n,?_⟩
    rw [abs_of_neg neg,abs_lt]
    constructor <;> linarith only [l,r,a,b]
  · obtain ⟨m,l,r⟩:=upper_strip pos hx
    obtain ⟨n,a,b⟩:=upper_strip pos hy
    refine ⟨m,n,?_⟩
    rw [abs_of_pos pos,abs_lt]
    constructor <;> linarith only [l,r,a,b]

theorem opposite_difference {x y e d : ℝ} (op : e*d < 0)
    (hx : ⌊x+e⌋≠⌊x⌋) (hy : ⌊y+d⌋≠⌊y⌋) :
    ∃ m n : ℤ, (x-m)-(y-n)≠0 ∧ |(x-m)-(y-n)| < |e|+|d| := by
  rcases mul_neg_iff.mp op with ⟨ep,dn⟩|⟨en,dp⟩
  · obtain ⟨m,l,r⟩:=upper_strip ep hx
    obtain ⟨n,a,b⟩:=lower_strip dn hy
    have sign:(x-m)-(y-n) < 0:=by linarith only [r,a]
    refine ⟨m,n,sign.ne,?_⟩
    rw [abs_of_neg sign,abs_of_pos ep,abs_of_neg dn]
    linarith only [l,b]
  · obtain ⟨m,l,r⟩:=lower_strip en hx
    obtain ⟨n,a,b⟩:=upper_strip dp hy
    have sign:0 < (x-m)-(y-n):=by linarith only [l,b]
    refine ⟨m,n,sign.ne',?_⟩
    rw [abs_of_pos sign,abs_of_neg en,abs_of_pos dp]
    linarith only [r,a]

#print axioms copy_block
#print axioms opposite_difference
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

