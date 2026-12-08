import MixedFareyGrowth
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
namespace MinkowskiSeparation.MixedGrowth

noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
noncomputable def bit (y:ℝ) (n:ℕ):Bool:=decide (address y (n+1)≠2*address y n)

theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩

theorem address_succ {y:ℝ} (yp:0≤y) (n:ℕ):
    address y (n+1)=2*address y n+(if bit y n then 1 else 0):=by
  obtain ⟨l,r⟩:=cell_address yp n
  obtain ⟨a,b⟩:=cell_address yp (n+1)
  rw [pow_succ] at a b
  have lo:2*(address y n:ℝ)<(address y (n+1):ℝ)+1:=by linarith only [l,b]
  have hi:(address y (n+1):ℝ)<2*((address y n:ℝ)+1):=by linarith only [a,r]
  have x:2*address y n<address y (n+1)+1:=by exact_mod_cast lo
  have z:address y (n+1)<2*(address y n+1):=by exact_mod_cast hi
  unfold bit;split <;> simp only [decide_eq_true_eq,ne_eq,not_not] at * <;> omega

def sideIndex (i:ℕ) (side:Bool):ℕ:=if side then i+1 else i

theorem constant_word {y:ℝ} (yp:0≤y) (side:Bool) (n t:ℕ)
    (h:∀ j<t,bit y (n+j)=side):
    sideIndex (address y (n+t)) side=2^t*sideIndex (address y n) side:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have rec_:=address_succ yp (n+t)
    rw [h t (by omega)] at rec_
    have old:=ih (fun j less=>h j (by omega))
    rw [←Nat.add_assoc,rec_,pow_succ]
    cases side <;> simp only [sideIndex,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at * <;> nlinarith only [old]

private theorem near_edge {y:ℝ} (yp:0≤y) (n:ℕ) (side:Bool):
    |y-(sideIndex (address y n) side:ℝ)/2^n| ≤ 1/(2:ℝ)^n:=by
  have pp:0<(2:ℝ)^n:=by positivity
  have abs_(u:ℝ):|u*2^n|=|u| *(2:ℝ)^n:=by rw [abs_mul,abs_of_pos pp]
  rw [←mul_le_mul_iff_of_pos_right pp,←abs_,div_mul_cancel₀ _ pp.ne',
    sub_mul,div_mul_cancel₀ _ pp.ne',abs_le]
  obtain ⟨l,r⟩:=cell_address yp n
  cases side <;> simp only [sideIndex,Bool.false_eq_true,if_true,if_false,Nat.cast_add,Nat.cast_one] <;>
    constructor <;> linarith only [l,r]

def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n

def DyadicLiouville (y:ℝ):Prop:=∀ e:ℕ,∃ n j:ℕ,0<n ∧ y≠(j:ℝ)/2^n ∧
    |y-(j:ℝ)/2^n| < 1/((2:ℝ)^n)^e

theorem dyadic_liouville {y:ℝ} (h:DyadicLiouville y):Liouville y:=by
  intro e
  obtain ⟨n,j,np,ne,ap⟩:=h e
  exact ⟨j,(2:ℤ)^n,one_lt_pow₀ (by norm_num) np.ne',by simpa using ne,by simpa using ap⟩

theorem dyadic_mix {y:ℝ} (yp:0≤y) (nd:Nondyadic y) (finite:¬DyadicLiouville y):
    ∃ K:ℕ,0<K ∧ ∀ a:ℕ,0<a → Mixed (bit y) a (K*a):=by
  unfold DyadicLiouville at finite
  push_neg at finite
  obtain ⟨p,avoid⟩:=finite
  let K:=p+2
  refine ⟨K,by dsimp [K];omega,?_⟩
  intro a ap dir
  by_contra! absent
  let t:=K*a-a
  have last:a+t=K*a:=by dsimp [t,K];rw [Nat.add_mul];omega
  have holds:∀ j<t,bit y (a+j)=(!dir):=by
    intro j hj
    have ne:=absent (a+j) (by omega) (by omega)
    cases dir <;> simpa using ne
  let i:=sideIndex (address y a) (!dir)
  have id_:=constant_word yp (!dir) a t holds
  change sideIndex (address y (a+t)) (!dir)=2^t*i at id_
  have near:=near_edge yp (a+t) (!dir)
  rw [id_,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel,←pow_add,last] at near
  have lower:=avoid a i ap (nd a i)
  have farther:a*p<K*a:=by dsimp [K];rw [Nat.add_mul,Nat.mul_comm p a];omega
  have upper:1/(2:ℝ)^(K*a)<1/((2:ℝ)^a)^p:=by
    rw [←pow_mul];exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) farther)
  exact (not_lt_of_ge lower) (near.trans_lt upper)

#print axioms dyadic_mix
end MinkowskiSeparation.MixedGrowth

