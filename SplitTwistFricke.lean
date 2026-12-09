import ReflectedTwistHeat
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex PowerfulEuclid.TwistSymbols Filter Topology
noncomputable def twistScale (b:ℕ):ℝ:=Real.pi/(4*b)

theorem twist_heat_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) {s:ℝ} (sp:0<s):
    periodicHeat (jacChar b) s=((twistScale b/s)^2:ℝ)*periodicHeat (jacChar b) ((twistScale b)^2/s):=by
  let L:ℝ:=4*b
  let x:=L^2*s/Real.pi
  let u:=Real.pi/x
  let A:ℂ:=(L/x^2:ℝ)*(2*(b:ℂ))
  let P:=periodicHeat (jacChar b)
  have bp:0 < (b:ℝ):=by exact_mod_cast NeZero.pos b
  have lp:0<L:=by dsimp [L];positivity
  have xp:0<x:=by dsimp [x];positivity
  have up:0<u:=div_pos Real.pi_pos xp
  have orig:=periodic_heat_dual_sum b (jacChar b) sp
  have D:HasSum (fun z=>A*fourTerm b u z) (P s):=by
    apply orig.congr_fun
    intro z
    rw [twist_residue_transform eq sq h t H T]
    change A*fourTerm b u z=(L/x^2:ℝ)*(-I*(z.1:ℂ))*(if Even z.2 then _ else 0)*(Real.exp _:ℝ)
    by_cases E:Even z.2
    · simp only [fourTerm,E,if_true,twistRaw]
      rw [show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)= -u*((z.1:ℝ)^2+(z.2:ℝ)^2) by dsimp [u];ring]
      dsimp only [A]
      ring
    · simp [E,fourTerm]
  have Q:HasSum (primaryTerm b u) (P u):=primary_full_sum b up
  have DD:=D.add (flipX.hasSum_iff.mpr D)
  have QQ:=(Q.add (flipX.hasSum_iff.mpr Q)).mul_left (A*2)
  have num:P s+P s=(A*2)*(P u+P u):=by
    apply DD.unique
    apply QQ.congr_fun
    intro z
    change A*fourTerm b u z+A*fourTerm b u (flipX z)=A*2*(primaryTerm b u z+primaryTerm b u (flipX z))
    rw [←mul_add,folded_terms];ring
  have E:u=(twistScale b)^2/s:=by
    dsimp [u,x,L,twistScale];field_simp [sp.ne',bp.ne',Real.pi_ne_zero]
    <;> ring
  have scale:A*2=(((twistScale b/s)^2:ℝ):ℂ):=by
    dsimp [A,x,L,twistScale]
    push_cast
    have B:(b:ℂ)≠0:=by exact_mod_cast bp.ne'
    have Pi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    have S:(s:ℂ)≠0:=by exact_mod_cast sp.ne'
    field_simp [B,Pi,S]
    <;> ring
  rw [scale,E] at num
  change P s=_ at *
  linear_combination num/2
#print axioms twist_heat_fricke
end PowerfulEuclid.CoefficientGrowth.GaussianShells
