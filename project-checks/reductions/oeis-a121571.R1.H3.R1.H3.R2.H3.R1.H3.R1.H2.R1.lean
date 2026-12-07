import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1

/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card=6675041

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card=6628461

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card=6646449

private theorem add_counts {v3 v4 v5 : ℕ} (p3 : v3=6675041) (p4 : v4=6628461) (p5 : v5=6646449) : v3+v4+v5=19949951 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  exact add_counts (v3:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card) (v4:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card) (v5:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
