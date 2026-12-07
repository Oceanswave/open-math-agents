import FanCounterexample
import FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FiniteFan.fan MinkowskiSeparation.Bisection.FiniteFan.mirror
  MinkowskiSeparation.Bisection.FiniteFan.mirror_dead MinkowskiSeparation.Bisection.FiniteFan.flip_right from FiniteFanCutoff
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection

private theorem left_witness {b d l h:ℤ} {i:ℕ} (bp:0 < b) (dp:0 < d) (ll:0 ≤ l)
    (ar:0 < area (b,d,l,h)) (g:0 ≤ midpoint (b,d,l,h)) (ip:0 < i)
    (hit:b+(i:ℤ)*(b+d) ≤ 2^i*((b-2*l)-(i:ℤ)*midpoint (b,d,l,h))):
    persistent (left (b,d,l,h)):=by
  let G:=midpoint (b,d,l,h)
  let F:=MinkowskiSeparation.Bisection.FiniteFan.fan b (b+d) (b-2*l) G 0
  have eq:F=left (b,d,l,h):=by simp [F,G,MinkowskiSeparation.Bisection.FiniteFan.fan,left]
  have pos:0 < area F:=by rw [eq];unfold area left midpoint at *;dsimp only at *;nlinarith only [ar]
  rw [←eq]
  exact fan_witness bp (add_pos bp dp) g (by omega) pos ip hit

private theorem state_witness (s:Registers) (i:ℕ) (bp:0 < s.1) (dp:0 < s.2.1)
    (ll:0 ≤ s.2.2.1) (hh:0 ≤ s.2.2.2) (ar:0 < area s) (ip:0 < i)
    (hit:outerDen s+(i:ℤ)*(s.1+s.2.1) ≤ 2^i*(margin s-(i:ℤ)*|midpoint s|)):
    persistent (other s):=by
  rcases s with ⟨b,d,l,h⟩
  let g:=midpoint (b,d,l,h)
  by_cases hdir:g ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by dsimp [g,midpoint] at hdir;omega
    have mg:margin (b,d,l,h)=d-2*h:=min_eq_right cmp
    have rev:midpoint (d,b,h,l)= -g:=by dsimp only [g,midpoint];ring
    rw [mg,abs_of_nonpos hdir,show outerDen (b,d,l,h)=d from if_pos hdir] at hit
    have mirrored:area (d,b,h,l)=area (b,d,l,h):=by dsimp [area];ring
    have proof_:persistent (left (d,b,h,l)):=left_witness dp bp hh (mirrored.trans_gt ar)
      (by rw [rev];omega) ip (by rw [rev,add_comm d b];exact hit)
    intro k
    rw [other,if_pos hdir,←MinkowskiSeparation.Bisection.FiniteFan.mirror_dead,
      MinkowskiSeparation.Bisection.FiniteFan.flip_right]
    exact proof_ k
  · have cmp:b-2*l ≤ d-2*h:=by dsimp [g,midpoint] at hdir;omega
    have mg:margin (b,d,l,h)=b-2*l:=min_eq_left cmp
    rw [mg,abs_of_nonneg (le_of_not_ge hdir),show outerDen (b,d,l,h)=b from if_neg hdir] at hit
    rw [other,if_neg hdir]
    exact left_witness bp dp ll ar (le_of_not_ge hdir) ip hit

theorem signed_fan_counterexample (n i:ℕ) (ip:0 < i)
    (hit:outerDen (registers n)+(i:ℤ)*((registers n).1+(registers n).2.1) ≤
      2^i*(margin (registers n)-(i:ℤ)*|midpoint (registers n)|)):
    ¬(type_of% @OMA.S_oeis_a048820.main):=by
  obtain ⟨bp,dp⟩:=den_positive n
  have sign:=signs n
  have l:0 ≤ (registers n).2.2.1:=by
    rw [←encode_path];apply sub_nonneg.mpr;exact_mod_cast sign.1
  have h:0 ≤ (registers n).2.2.2:=by
    rw [←encode_path];apply sub_nonneg.mpr;exact_mod_cast sign.2
  have ar:0 < area (registers n):=by rw [area_along_path];positivity
  have live:=state_witness _ _ bp dp l h ar ip hit
  intro full
  obtain ⟨k,dead⟩:=five_iff.mp full n
  have active:=live k
  rw [dead] at active
  contradiction

theorem five_of_clear_edges (h:∀ n:ℕ,3000000 ≤ 16+n → passes (registers n) →
    ∃ k:ℕ,margin (registers n) < (k:ℤ)*|midpoint (registers n)| ∧
      edgeClear (outerDen (registers n)) ((registers n).1+(registers n).2.1)
        (margin (registers n)) |midpoint (registers n)| k):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_sharp_iff.mpr
  intro n late candidate
  obtain ⟨k,stop,clear⟩:=h n late candidate
  exact ⟨k,clear_sibling _ _ stop clear⟩
#print axioms signed_fan_counterexample
#print axioms five_of_clear_edges
end MinkowskiSeparation.Bisection.FanDecision

