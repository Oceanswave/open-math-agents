import OMAReductions.R_oeis_a121571_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H2_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H3_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H4_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1
import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R2

namespace NoeProject
theorem compose
    (leaf1 : OMA.R_oeis_a121571_R1.H1)
    (leaf2 : OMA.R_oeis_a121571_R1.H2)
    (leaf3 : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H1)
    (leaf4 : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H2)
    (leaf5 : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H3)
    (leaf6 : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H4)
    (leaf7 : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H1)
    (leaf8 : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2)
    (leaf9 : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H3)
    (leaf10 : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4)
    (leaf11 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1.H1)
    (leaf12 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1.H2)
    (leaf13 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1.H3)
    (leaf14 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H2_R1.H1)
    (leaf15 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H2_R1.H2)
    (leaf16 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1.H1)
    (leaf17 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1.H2)
    (leaf18 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1.H3)
    (leaf19 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1.H4)
    (leaf20 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1.H1)
    (leaf21 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1.H2)
    (leaf22 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R1.H1)
    (leaf23 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R1.H2)
    (leaf24 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H3_R1.H1)
    (leaf25 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H3_R1.H2)
    (leaf26 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H4_R1.H1)
    (leaf27 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H4_R1.H2)
    (leaf28 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1.H1)
    (leaf29 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1.H2)
    (leaf30 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1.H3)
    (leaf31 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.H1)
    (leaf32 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.H2)
    (leaf33 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.H3)
    (leaf34 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1.H1)
    (leaf35 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1.H2)
    (leaf36 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1.H3)
    (leaf37 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.H1)
    (leaf38 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.H2)
    (leaf39 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.H3)
    (leaf40 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.H4)
    (leaf41 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1.H1)
    (leaf42 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1.H1)
    (leaf43 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1.H2)
    (leaf44 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1.H3)
    (leaf45 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1.H4)
    (leaf46 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1.H1)
    (leaf47 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1.H2)
    (leaf48 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1.H3)
    (leaf49 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1.H4)
    (leaf50 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.H1)
    (leaf51 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.H2)
    (leaf52 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.H3)
    (leaf53 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.H4)
    (leaf54 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H1)
    (leaf55 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H2)
    (leaf56 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H3)
    (leaf57 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H4) :
    type_of% @OMA.S_oeis_a121571.main :=
  (OMA.R_oeis_a121571_R1.main leaf1 leaf2 (OMA.R_oeis_a121571_R1_H3_R1.main (OMA.R_oeis_a121571_R1_H3_R1_H1_R1.main leaf3 leaf4 leaf5 leaf6) (OMA.R_oeis_a121571_R1_H3_R1_H2_R1.main leaf7 leaf8 leaf9 leaf10) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2.main (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1.main leaf11 leaf12 leaf13) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H2_R1.main leaf14 leaf15) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.main (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1.main leaf16 leaf17 leaf18 leaf19) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1.main (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1.main leaf20 leaf21) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R1.main leaf22 leaf23) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H3_R1.main leaf24 leaf25) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H4_R1.main leaf26 leaf27)) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.main (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1.main leaf28 leaf29 leaf30) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.main leaf31 leaf32 leaf33) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1.main leaf34 leaf35 leaf36) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.main leaf37 leaf38 leaf39 leaf40))) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1.main leaf41 (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1.main leaf42 leaf43 leaf44 leaf45) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1.main leaf46 leaf47 leaf48 leaf49) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.main leaf50 leaf51 leaf52 leaf53))) (OMA.R_oeis_a121571_R1_H3_R1_H4_R2.main leaf54 leaf55 leaf56 leaf57)))
#print axioms compose
end NoeProject
