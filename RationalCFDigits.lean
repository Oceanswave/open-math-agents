import GaussPackets
import DyadicFiber
namespace MinkowskiCF
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
def quotientAt (v : ℕ×ℕ) : ℕ→ℕ
  | 0=>v.2/v.1
  | i+1=>quotientAt (v.2%v.1,v.1) i

theorem rational_quotient (a b i : ℕ) :
    coefficient ((G^[i]) ((a:ℝ)/b))=quotientAt (a,b) i := by
  induction i generalizing a b with
  | zero=>
    simpa [coefficient,quotientAt,one_div,inv_div,Nat.floor_div_natCast]
  | succ i ih=>
    have cf : coefficient ((a:ℝ)/b)=b/a:=by
      simp [coefficient,one_div,inv_div,Nat.floor_div_natCast]
    have step : G ((a:ℝ)/b)=((b%a:ℕ):ℝ)/a:=by
      rw [G,cf,one_div,inv_div]
      by_cases z : a=0
      · simp [z]
      have ap : (a:ℝ)≠0:=by exact_mod_cast z
      apply (eq_div_iff ap).mpr
      have e : ((b%a:ℕ):ℝ)+(a:ℝ)*(b/a:ℕ)=b:=by exact_mod_cast Nat.mod_add_div b a
      field_simp [ap]
      linarith only [e]
    rw [Function.iterate_succ_apply,step,ih]
    rfl

def referenceDigits (n j i : ℕ) : ℕ := quotientAt (vertex (n+1) (2*j+1)) i

theorem packet_values {n j c : ℕ} (packet : Packet n j c)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (inside_ : Inside n j (f x)) (fit : j<2^n) :
    ∀ i<c,coefficient ((G^[i]) x)=referenceDigits n j i := by
  let y:=(2*(j:ℝ)+1)/2^(n+1)
  have pos : (0:ℝ)<2^n:=by positivity
  have fit' : (j:ℝ)+1≤(2:ℝ)^n:=by exact_mod_cast fit
  have yp : 0<y:=by dsimp [y];positivity
  have yl : y<1:=by
    dsimp [y]
    rw [div_lt_one (by positivity),pow_succ]
    linarith only [fit']
  obtain ⟨z,hz,eq⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1
    (show y∈Icc (f 0) (f 1) by rw [hf.2.1,hf.2.2.1];exact ⟨yp.le,yl.le⟩)
  have strict : z∈Ioo (0:ℝ) 1:=by
    refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
    · intro e;rw [←e,hf.2.1] at eq;linarith
    · intro e;rw [e,hf.2.2.1] at eq;linarith
  have dec : f z=((2*j+1:ℕ):ℝ)/2^(n+1):=by simpa [y] using eq
  have pointEq:=MinkowskiLocalSlopes.Mesh.Orbit.dyadic_fiber hf hz (n+1) (2*j+1) dec
  have scaled : (2:ℝ)^n*y=j+1/2:=by dsimp [y];rw [pow_succ];field_simp <;> ring
  have idx : Inside n j (f z):=by rw [Inside,eq,scaled];constructor <;> linarith
  intro i hi
  have same:=(packet hf hx strict inside_ idx).1 i hi
  rw [pointEq] at same
  exact same.trans (rational_quotient _ _ _)
#print axioms packet_values
end MinkowskiCF

