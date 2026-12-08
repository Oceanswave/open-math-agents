import FixedContactExcluded
import NativeRegisterDecision
import NativeContactComplexity
import NativeSturmianReduction
import NativePalindromeReduction
namespace MinkowskiSeparation.MixedGrowth.Chords

theorem contact_consequence_1 : OMA.R_oeis_a048820_R1_H3_R13_H1_R2.H3 := by
  refine ⟨_,MinkowskiConstruction.exists_question,?_⟩
  intro x half fx
  exact MinkowskiSeparation.MixedGrowth.Chords.no_fixed_contact MinkowskiConstruction.exists_question half fx

theorem contact_consequence_2 : OMA.R_oeis_a048820_R1_H3_R17_H1_R1.H2 := by
  intro f hf contact a wa b wb fa fb ca cb
  exact (MinkowskiSeparation.MixedGrowth.Chords.no_fixed_contact hf ⟨by linarith only [wa.1],by linarith only [wa.2]⟩ fa ca).elim

theorem contact_consequence_3 : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R1.H1 := by
  intro f hf x win fx con
  exact (MinkowskiSeparation.MixedGrowth.Chords.no_fixed_contact hf ⟨by linarith only [win.1],by linarith only [win.2]⟩ fx con).elim

theorem contact_consequence_4 : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2.H1 := by
  intro f hf x win fx con
  exact (MinkowskiSeparation.MixedGrowth.Chords.no_fixed_contact hf ⟨by linarith only [win.1],by linarith only [win.2]⟩ fx con).elim

theorem contact_consequence_5 : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1.H1 := by
  intro f hf x win fx con
  exact (MinkowskiSeparation.MixedGrowth.Chords.no_fixed_contact hf ⟨by linarith only [win.1],by linarith only [win.2]⟩ fx con).elim

#print axioms contact_consequence_1
#print axioms contact_consequence_2
#print axioms contact_consequence_3
#print axioms contact_consequence_4
#print axioms contact_consequence_5
end MinkowskiSeparation.MixedGrowth.Chords
