import ChordHullSupport
import FiniteRepeatCompactness
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

theorem bit_extremes (s : ℕ → Bool) (a L : ℕ) :
    (block s a L=0 → ∀ i < L,s (a+i)=false) ∧
    (block s a L+1=2^L → ∀ i < L,s (a+i)=true) := by
  induction L with
  | zero=>constructor <;> omega
  | succ k ih=>
    have lim:=block_lt s a k
    constructor
    · intro eq i hi
      rw [block.eq_2] at eq
      cases dig:s (a+k) <;> simp only [dig,Bool.false_eq_true,if_false,if_true] at eq
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with before|e
        · exact ih.1 (by omega) i before
        · simpa only [e] using dig
      · omega
    · intro eq i hi
      rw [block.eq_2,pow_succ] at eq
      cases dig:s (a+k) <;> simp only [dig,Bool.false_eq_true,if_false,if_true] at eq
      · omega
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with before|e
        · exact ih.2 (by omega) i before
        · simpa only [e] using dig

theorem mixed_eight (s : ℕ → Bool) (n : ℕ) (mix : Mixed s n (n+8)) :
    0 < block s n 8 ∧ block s n 8+1 < 256 := by
  obtain ⟨i,il,ir,zero⟩:=mix false
  obtain ⟨j,jl,jr,one⟩:=mix true
  have lim:=block_lt s n 8
  have a:=bit_extremes s n 8
  constructor
  · by_contra! empty
    have h:=a.1 (by omega) (j-n) (by omega)
    rw [Nat.add_sub_of_le jl,one] at h
    contradiction
  · by_contra! full
    have h:=a.2 (by norm_num at lim ⊢;omega) (i-n) (by omega)
    rw [Nat.add_sub_of_le il,zero] at h
    contradiction

theorem word_brackets (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f) (s : ℕ → Bool) :
    ∃ x ∈ Icc (0:ℝ) 1, bracketsGraph f x (block s 0) := by
  let j:=block s 0
  let I:=fun n:ℕ=>Icc (point n (j n)) (point n (j n+1))
  have small (n : ℕ) : j n < 2^n:=block_lt s 0 n
  have nonempty (n : ℕ) : (I n).Nonempty:=Set.nonempty_Icc.mpr (point_order (by omega) (small n))
  have nest (n : ℕ) : I (n+1) ⊆ I n:=by
    intro x hx
    obtain ⟨l,r⟩:=hx
    have size:=small n
    have upper:2*(j n+1) ≤ 2^(n+1):=by rw [pow_succ];omega
    have dig:j (n+1)=2*j n+(if s n then 1 else 0):=by simp [j,block]
    have left_:2*j n ≤ j (n+1):=by rw [dig];split <;> omega
    have right_:j (n+1)+1 ≤ 2*(j n+1):=by rw [dig];split <;> omega
    have L:=point_order left_ (small (n+1)).le
    have R:=point_order right_ upper
    simp only [point,even_vertex] at L R
    exact ⟨L.trans l,r.trans R⟩
  obtain ⟨x,h⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I nest nonempty isCompact_Icc (fun _=>isClosed_Icc)
  have all_:=Set.mem_iInter.mp h
  have dom:x∈Icc (0:ℝ) 1:=by
    have g:=all_ 0
    simpa [I,j,block,point,vertex] using g
  refine ⟨x,dom,?_⟩
  intro n
  obtain ⟨l,r⟩:=all_ n
  obtain ⟨lu,lv⟩:=mesh_value hf (small n).le
  obtain ⟨ru,rv⟩:=mesh_value hf (show j n+1 ≤ 2^n from small n)
  have left_:=Orbit.increasing hf lu dom l
  have right_:=Orbit.increasing hf dom ru r
  rw [lv] at left_
  rw [rv] at right_
  have p:0 < (2:ℝ)^n:=by positivity
  exact ⟨small n,l,r,by simpa only [mul_comm] using (div_le_iff₀ p).mp left_,
     by simpa only [mul_comm,Nat.cast_add,Nat.cast_one] using (le_div_iff₀ p).mp right_⟩

theorem word_addresses {f : ℝ → ℝ} {s : ℕ → Bool} {x : ℝ} (base : bracketsGraph f x (block s 0))
    (mix : ∀ n : ℕ,Mixed s n (n+8)) :
    (∀ n : ℕ,(block s 0 n:ℝ) < (2:ℝ)^n*f x ∧ (2:ℝ)^n*f x < (block s 0 n:ℝ)+1) ∧
    bit (f x)=s := by
  have inside (n : ℕ) : (block s 0 n:ℝ) < (2:ℝ)^n*f x ∧ (2:ℝ)^n*f x < (block s 0 n:ℝ)+1 := by
    have lower:=(base (n+8)).2.2.2.1
    have upper:=(base (n+8)).2.2.2.2
    obtain ⟨a,b⟩:=mixed_eight s n (mix n)
    rw [block_append,pow_add] at lower upper
    push_cast at lower upper
    norm_num at lower upper
    have A:(0:ℝ) < block s n 8:=by exact_mod_cast a
    have B:(block s n 8:ℝ)+1 < 256:=by exact_mod_cast b
    constructor <;> linarith only [lower,upper,A,B]
  refine ⟨inside,?_⟩
  have fp:0 ≤ f x:=by have h:=(inside 0).1;simpa [block] using h.le
  have address_ (n : ℕ) : address (f x) n=block s 0 n :=
    (Nat.floor_eq_iff (mul_nonneg (by positivity) fp)).mpr ⟨(inside n).1.le,(inside n).2⟩
  funext n
  unfold bit
  rw [address_,address_,block.eq_2,Nat.zero_add]
  cases s n <;> simp

#print axioms word_brackets
#print axioms word_addresses
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

