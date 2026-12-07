import TwoSidedFanDecision
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection

def hitAt (c e w m g:ℤ) (i:ℕ):Prop:=e+(i:ℤ)*w ≤ c*(2:ℤ)^i*(m-(i:ℤ)*g)
def nearEnd (t i:ℕ):Prop:=i ≤ 1 ∨ t ≤ i+3

private theorem hit_next {c e w m g:ℤ} {i:ℕ} (cp:0 ≤ c) (ep:0 ≤ e) (wp:0 ≤ w)
    (early:2 ≤ i) (room:((i:ℤ)+4)*g ≤ m) (hit:hitAt c e w m g i):
    hitAt c e w m g (i+1):=by
  let P:=c*2^i
  let u:=m-(i:ℤ)*g
  let D:=e+(i:ℤ)*w
  have pn:0 ≤ P:=mul_nonneg cp (by positivity)
  have enough:2*w ≤ D:=by
    have h:=mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by exact_mod_cast early) wp
    dsimp only [D];linarith only [h,ep]
  have grow:3*u ≤ 4*(u-g):=by dsimp only [u];nlinarith only [room]
  have more:=mul_le_mul_of_nonneg_left grow pn
  change D ≤ P*u at hit
  have bound:D+w ≤ 2*P*(u-g):=by nlinarith only [more,hit,enough]
  unfold hitAt
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  dsimp only [D,P,u] at bound
  nlinarith only [bound]

theorem maximal_probe {c e w m g:ℤ} {i t:ℕ} (cp:0 ≤ c) (ep:0 ≤ e) (wp:0 ≤ w)
    (gp:0 ≤ g) (fits:(t:ℤ)*g ≤ m) (it:i ≤ t) (hit:hitAt c e w m g i):
    ∃ j:ℕ,i ≤ j ∧ j ≤ t ∧ nearEnd t j ∧ hitAt c e w m g j:=by
  by_cases near:nearEnd t i
  · exact ⟨i,le_rfl,it,near,hit⟩
  · have far:1 < i ∧ i+3 < t:=by unfold nearEnd at near;omega
    have induction_ (k:ℕ) (lo:i ≤ k) (hi:k ≤ t-3):hitAt c e w m g k:=by
      induction k,lo using Nat.le_induction with
      | base=>exact hit
      | succ k bound ih=>
        apply hit_next cp ep wp (by omega) _ (ih (by omega))
        apply le_trans _ fits
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k+4 ≤ t)) gp
    exact ⟨t-3,by omega,by omega,Or.inr (by omega),induction_ _ (by omega) le_rfl⟩

theorem six_clear {e w m g:ℤ} {t:ℕ} (ep:0 ≤ e) (wp:0 ≤ w) (gp:0 ≤ g)
    (fits:(t:ℤ)*g ≤ m)
    (clear:∀ j:ℕ,j ≤ t → nearEnd t j → ¬hitAt 2 e w m g j):
    edgeClear e w m g (t+1):=by
  intro i small
  by_contra! high
  have hit:hitAt 2 e w m g i:=by simpa only [hitAt,pow_succ,mul_comm ((2:ℤ)^i) 2] using high
  obtain ⟨j,_,jt,near,h⟩:=maximal_probe (by decide : (0:ℤ) ≤ 2) ep wp gp fits (by omega : i ≤ t) hit
  exact clear j jt near h

theorem six_detect {e w m g:ℤ} {t:ℕ} (ep:0 ≤ e) (wp:0 ≤ w) (gp:0 ≤ g)
    (fits:(t:ℤ)*g ≤ m):
    (∃ i:ℕ,0 < i ∧ i ≤ t ∧ hitAt 1 e w m g i) ↔
    ∃ j:ℕ,0 < j ∧ j ≤ t ∧ nearEnd t j ∧ hitAt 1 e w m g j:=by
  constructor
  · rintro ⟨i,pos,le,h⟩
    obtain ⟨j,ij,jt,near,hj⟩:=maximal_probe (by decide : (0:ℤ) ≤ 1) ep wp gp fits le h
    exact ⟨j,by omega,jt,near,hj⟩
  · rintro ⟨j,h,lt,_,v⟩;exact ⟨j,h,lt,v⟩

#print axioms maximal_probe
#print axioms six_clear
#print axioms six_detect
end MinkowskiSeparation.Bisection.FanDecision

