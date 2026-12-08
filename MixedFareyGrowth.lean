import FareyHeightSeparation
namespace MinkowskiSeparation.MixedGrowth

def pair (bits:ℕ→Bool):ℕ→ℕ×ℕ
  | 0=>(1,1)
  | n+1=>let p:=pair bits n
         if bits n then (p.1+p.2,p.2) else (p.1,p.1+p.2)

def height (bits:ℕ→Bool) (n:ℕ):=min (pair bits n).1 (pair bits n).2

theorem grow_coordinates (bits:ℕ→Bool):Monotone (fun n=>(pair bits n).1) ∧ Monotone (fun n=>(pair bits n).2):=by
  constructor <;> apply monotone_nat_of_le_succ <;> intro n <;> rw [pair] <;> split <;> simp

theorem height_mono (bits:ℕ→Bool):Monotone (height bits):=by
  obtain ⟨a,b⟩:=grow_coordinates bits
  intro x y le;exact min_le_min (a le) (b le)

theorem sum_growth (bits:ℕ→Bool) (n t:ℕ):
    (pair bits n).1+(pair bits n).2+t*height bits n≤(pair bits (n+t)).1+(pair bits (n+t)).2:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have low:=height_mono bits (show n≤n+t by omega)
    have a:=low.trans (min_le_left (pair bits (n+t)).1 (pair bits (n+t)).2)
    have b:=low.trans (min_le_right (pair bits (n+t)).1 (pair bits (n+t)).2)
    rw [←Nat.add_assoc,pair.eq_2,Nat.succ_mul]
    split <;> dsimp only <;> omega

def Mixed (bits:ℕ→Bool) (a b:ℕ):Prop:=∀ dir:Bool,∃ j:ℕ,a≤j ∧ j<b ∧ bits j=dir

theorem mixed_height {bits:ℕ→Bool} {a b:ℕ} (both:Mixed bits a b):
    max (pair bits a).1 (pair bits a).2 ≤ height bits b:=by
  obtain ⟨j,hj,jb,r⟩:=both true
  obtain ⟨k,hk,kb,l⟩:=both false
  obtain ⟨am,bm⟩:=grow_coordinates bits
  have aj:=am hj;have bj:=bm hj
  have ak:=am hk;have bk:=bm hk
  have ej:=am (show j+1≤b by omega)
  have ek:=bm (show k+1≤b by omega)
  change (pair bits (j+1)).1 ≤ (pair bits b).1 at ej
  change (pair bits (k+1)).2 ≤ (pair bits b).2 at ek
  rw [pair,if_pos r] at ej
  rw [pair,if_neg (by simp [l])] at ek
  dsimp only at *
  unfold height;omega

theorem multiply_height {bits:ℕ→Bool} {K:ℕ} (mix:∀ a:ℕ,0<a → Mixed bits a (K*a))
    (n:ℕ) (pos:0<n):n*height bits n ≤ height bits ((3*K)*n):=by
  have s:=sum_growth bits n (2*n)
  rw [show n+2*n=3*n by omega] at s
  have h:=mixed_height (mix (3*n) (by omega))
  rw [show K*(3*n)=3*K*n by ring] at h
  have l:=(le_max_left (pair bits (3*n)).1 (pair bits (3*n)).2).trans h
  have r:=(le_max_right (pair bits (3*n)).1 (pair bits (3*n)).2).trans h
  rw [Nat.mul_assoc] at s
  omega

theorem arbitrary_power {bits:ℕ→Bool} {K:ℕ} (kp:0<K) (mix:∀ a:ℕ,0<a → Mixed bits a (K*a))
    (k t:ℕ) (tp:0<t):t^k ≤ height bits ((3*K)^k*t):=by
  induction k with
  | zero=>
    simpa only [pow_zero,one_mul,show height bits 0=1 by rfl] using (height_mono bits (Nat.zero_le t))
  | succ k ih=>
    let n:=(3*K)^k*t
    have scale:0<(3*K)^k:=by positivity
    have nt:t≤n:=Nat.le_mul_of_pos_left _ scale
    have h:=multiply_height mix n (by omega)
    rw [pow_succ,pow_succ (3*K),Nat.mul_right_comm _ (3*K) t]
    change t^k*t ≤ height bits (n*(3*K))
    rw [Nat.mul_comm n (3*K)]
    rw [Nat.mul_comm (t^k) t];exact (Nat.mul_le_mul nt ih).trans h

#print axioms arbitrary_power
end MinkowskiSeparation.MixedGrowth

