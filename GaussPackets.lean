import GaussBinaryStep
namespace MinkowskiCF
open Set OMA.S_oeis_a048820

def ends : ℕ→ℕ→ℕ→Bool
  | 0,n,j=>decide (n=0 ∧ j=0)
  | c+1,n,j=>decide (0<j ∧ j.log2<n) && ends c j.log2 (2^(j.log2+1)-1-j)

def mirror (t : ℝ) := 1-t
def remainder (n j : ℕ) (t : ℝ) := (2:ℝ)^n*t-j
def agree (c : ℕ) (x y : ℝ) := ∀ i<c,coefficient ((G^[i]) x)=coefficient ((G^[i]) y)

theorem read_packet {n j c : ℕ} (ok : ends c n j=true)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (px : Inside n j (f x)) (py : Inside n j (f y)) :
    agree c x y ∧ (G^[c]) x∈Ioo (0:ℝ) 1 ∧ (G^[c]) y∈Ioo (0:ℝ) 1 ∧
    f ((G^[c]) x)=(mirror^[c]) (remainder n j (f x)) ∧
    f ((G^[c]) y)=(mirror^[c]) (remainder n j (f y)) := by
  induction c generalizing n j x y with
  | zero=>
    obtain ⟨rfl,rfl⟩:=of_decide_eq_true ok
    exact ⟨by intro i hi;omega,hx,hy,by simp [remainder],by simp [remainder]⟩
  | succ c ih=>
    simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨nz,fit⟩,rest⟩:=ok
    obtain ⟨ax,gx,wx,rx⟩:=read_step hf hx px nz fit
    obtain ⟨ay,gy,wy,ry⟩:=read_step hf hy py nz fit
    obtain ⟨sync,ix,iy,fx,fy⟩:=ih rest gx gy wx wy
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,Function.iterate_succ_apply,Function.iterate_succ_apply]
    refine ⟨?_,ix,iy,?_,?_⟩
    · intro i hi
      cases i with
      | zero=>exact ax.trans ay.symm
      | succ i=>simp only [Function.iterate_succ_apply];exact sync i (by omega)
    · exact fx.trans (congrArg (mirror^[c]) rx)
    · exact fy.trans (congrArg (mirror^[c]) ry)

def Packet (n j c : ℕ) : Prop :=
  ∀ {f : ℝ→ℝ}, IsMinkowskiQuestionMark f → ∀ {x y : ℝ},
    x∈Ioo (0:ℝ) 1 → y∈Ioo (0:ℝ) 1 → Inside n j (f x) → Inside n j (f y) →
    agree c x y ∧ (G^[c]) x∈Ioo (0:ℝ) 1 ∧ (G^[c]) y∈Ioo (0:ℝ) 1 ∧
      f ((G^[c]) x)=remainder n j (f x) ∧ f ((G^[c]) y)=remainder n j (f y)

theorem leaf {n j h : ℕ} (ok : ends (2*h) n j=true) : Packet n j (2*h) := by
  have inv : Function.Involutive mirror:=by intro x;unfold mirror;ring
  have even : mirror^[2*h]=id:=by
    rw [Function.iterate_mul,show mirror^[2]=id from funext inv,Function.iterate_id]
  intro f hf x y hx hy px py
  simpa only [even,id_eq] using read_packet ok hf hx hy px py

private theorem prefix_split {n m a b : ℕ} (fit : b<2^m) {t : ℝ} (word : Inside (n+m) (a*2^m+b) t) :
    Inside n a t ∧ Inside m b (remainder n a t) ∧ remainder m b (remainder n a t)=remainder (n+m) (a*2^m+b) t := by
  have parts : (0:ℝ)≤b ∧ (b:ℝ)+1≤(2:ℝ)^m:=⟨Nat.cast_nonneg _,by exact_mod_cast fit⟩
  have scale : (2:ℝ)^(n+m)*t=2^m*(2^n*t):=by rw [pow_add];ring
  rcases word with ⟨lo,hi⟩
  push_cast at lo hi
  rw [scale] at lo hi
  have pos : (0:ℝ)<2^m:=by positivity
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · apply (mul_lt_mul_iff_right₀ pos).mp
    linarith only [lo,parts.1,mul_comm (a:ℝ) ((2:ℝ)^m)]
  · apply (mul_lt_mul_iff_right₀ pos).mp
    nlinarith only [hi,parts.2]
  · unfold remainder; nlinarith only [lo]
  · unfold remainder; nlinarith only [hi]
  · unfold remainder
    push_cast
    rw [pow_add]
    ring

theorem join {n m a b c d : ℕ} (front : Packet n a c) (back : Packet m b d) (fit : b<2^m) :
    Packet (n+m) (a*2^m+b) (c+d) := by
  intro f hf x y hx hy px py
  obtain ⟨p0,p1,ex⟩:=prefix_split fit px
  obtain ⟨q0,q1,ey⟩:=prefix_split fit py
  obtain ⟨A,x0,y0,fx,fy⟩:=front hf hx hy p0 q0
  rw [←fx] at p1 ex
  rw [←fy] at q1 ey
  obtain ⟨B,x1,y1,gx,gy⟩:=back hf x0 y0 p1 q1
  have travel (e : ℕ) (t : ℝ) : (G^[c+e]) t=(G^[e]) ((G^[c]) t):=by rw [Nat.add_comm,Function.iterate_add_apply]
  refine ⟨?_,travel d x ▸ x1,travel d y ▸ y1,?_,?_⟩
  · intro i hi
    by_cases first : i<c
    · exact A i first
    · obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt first)
      rw [travel,travel]
      exact B r (by omega)
  · rw [travel,gx,ex]
  · rw [travel,gy,ey]
#print axioms join
end MinkowskiCF

