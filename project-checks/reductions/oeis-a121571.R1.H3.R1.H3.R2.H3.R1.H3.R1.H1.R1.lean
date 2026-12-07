import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1

/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card=6626818

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card=6655156

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card=6682928

private theorem add_counts {v0 v1 v2 : ℕ} (p0 : v0=6626818) (p1 : v1=6655156) (p2 : v2=6682928) : v0+v1+v2=19964902 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3
  exact add_counts (v0:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card) (v1:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card) (v2:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
