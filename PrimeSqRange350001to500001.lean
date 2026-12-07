import PrimeSqBlock21875to22035
import PrimeSqBlock22035to22195
import PrimeSqBlock22195to22355
import PrimeSqBlock22355to22515
import PrimeSqBlock22515to22675
import PrimeSqBlock22675to22835
import PrimeSqBlock22835to22995
import PrimeSqBlock22995to23155
import PrimeSqBlock23155to23315
import PrimeSqBlock23315to23475
import PrimeSqBlock23475to23635
import PrimeSqBlock23635to23795
import PrimeSqBlock23795to23955
import PrimeSqBlock23955to24115
import PrimeSqBlock24115to24275
import PrimeSqBlock24275to24435
import PrimeSqBlock24435to24595
import PrimeSqBlock24595to24755
import PrimeSqBlock24755to24915
import PrimeSqBlock24915to25075
import PrimeSqBlock25075to25235
import PrimeSqBlock25235to25395
import PrimeSqBlock25395to25555
import PrimeSqBlock25555to25715
import PrimeSqBlock25715to25875
import PrimeSqBlock25875to26035
import PrimeSqBlock26035to26195
import PrimeSqBlock26195to26355
import PrimeSqBlock26355to26515
import PrimeSqBlock26515to26675
import PrimeSqBlock26675to26835
import PrimeSqBlock26835to26995
import PrimeSqBlock26995to27155
import PrimeSqBlock27155to27315
import PrimeSqBlock27315to27475
import PrimeSqBlock27475to27635
import PrimeSqBlock27635to27795
import PrimeSqBlock27795to27955
import PrimeSqBlock27955to28115
import PrimeSqBlock28115to28275
import PrimeSqBlock28275to28435
import PrimeSqBlock28435to28595
import PrimeSqBlock28595to28755
import PrimeSqBlock28755to28915
import PrimeSqBlock28915to29075
import PrimeSqBlock29075to29235
import PrimeSqBlock29235to29395
import PrimeSqBlock29395to29555
import PrimeSqBlock29555to29715
import PrimeSqBlock29715to29875
import PrimeSqBlock29875to30035
import PrimeSqBlock30035to30195
import PrimeSqBlock30195to30355
import PrimeSqBlock30355to30515
import PrimeSqBlock30515to30675
import PrimeSqBlock30675to30835
import PrimeSqBlock30835to30995
import PrimeSqBlock30995to31155
import PrimeSqBlock31155to31250
namespace PowerfulEuclid.Cube.Primitive
theorem primes350001to500001 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 350001≤p) (hi : p<500001) : SquareGoal p := by
  by_cases h21875 : p<352561
  · exact primeSqFrom21875 pr mod (by omega) h21875
  by_cases h22035 : p<355121
  · exact primeSqFrom22035 pr mod (by omega) h22035
  by_cases h22195 : p<357681
  · exact primeSqFrom22195 pr mod (by omega) h22195
  by_cases h22355 : p<360241
  · exact primeSqFrom22355 pr mod (by omega) h22355
  by_cases h22515 : p<362801
  · exact primeSqFrom22515 pr mod (by omega) h22515
  by_cases h22675 : p<365361
  · exact primeSqFrom22675 pr mod (by omega) h22675
  by_cases h22835 : p<367921
  · exact primeSqFrom22835 pr mod (by omega) h22835
  by_cases h22995 : p<370481
  · exact primeSqFrom22995 pr mod (by omega) h22995
  by_cases h23155 : p<373041
  · exact primeSqFrom23155 pr mod (by omega) h23155
  by_cases h23315 : p<375601
  · exact primeSqFrom23315 pr mod (by omega) h23315
  by_cases h23475 : p<378161
  · exact primeSqFrom23475 pr mod (by omega) h23475
  by_cases h23635 : p<380721
  · exact primeSqFrom23635 pr mod (by omega) h23635
  by_cases h23795 : p<383281
  · exact primeSqFrom23795 pr mod (by omega) h23795
  by_cases h23955 : p<385841
  · exact primeSqFrom23955 pr mod (by omega) h23955
  by_cases h24115 : p<388401
  · exact primeSqFrom24115 pr mod (by omega) h24115
  by_cases h24275 : p<390961
  · exact primeSqFrom24275 pr mod (by omega) h24275
  by_cases h24435 : p<393521
  · exact primeSqFrom24435 pr mod (by omega) h24435
  by_cases h24595 : p<396081
  · exact primeSqFrom24595 pr mod (by omega) h24595
  by_cases h24755 : p<398641
  · exact primeSqFrom24755 pr mod (by omega) h24755
  by_cases h24915 : p<401201
  · exact primeSqFrom24915 pr mod (by omega) h24915
  by_cases h25075 : p<403761
  · exact primeSqFrom25075 pr mod (by omega) h25075
  by_cases h25235 : p<406321
  · exact primeSqFrom25235 pr mod (by omega) h25235
  by_cases h25395 : p<408881
  · exact primeSqFrom25395 pr mod (by omega) h25395
  by_cases h25555 : p<411441
  · exact primeSqFrom25555 pr mod (by omega) h25555
  by_cases h25715 : p<414001
  · exact primeSqFrom25715 pr mod (by omega) h25715
  by_cases h25875 : p<416561
  · exact primeSqFrom25875 pr mod (by omega) h25875
  by_cases h26035 : p<419121
  · exact primeSqFrom26035 pr mod (by omega) h26035
  by_cases h26195 : p<421681
  · exact primeSqFrom26195 pr mod (by omega) h26195
  by_cases h26355 : p<424241
  · exact primeSqFrom26355 pr mod (by omega) h26355
  by_cases h26515 : p<426801
  · exact primeSqFrom26515 pr mod (by omega) h26515
  by_cases h26675 : p<429361
  · exact primeSqFrom26675 pr mod (by omega) h26675
  by_cases h26835 : p<431921
  · exact primeSqFrom26835 pr mod (by omega) h26835
  by_cases h26995 : p<434481
  · exact primeSqFrom26995 pr mod (by omega) h26995
  by_cases h27155 : p<437041
  · exact primeSqFrom27155 pr mod (by omega) h27155
  by_cases h27315 : p<439601
  · exact primeSqFrom27315 pr mod (by omega) h27315
  by_cases h27475 : p<442161
  · exact primeSqFrom27475 pr mod (by omega) h27475
  by_cases h27635 : p<444721
  · exact primeSqFrom27635 pr mod (by omega) h27635
  by_cases h27795 : p<447281
  · exact primeSqFrom27795 pr mod (by omega) h27795
  by_cases h27955 : p<449841
  · exact primeSqFrom27955 pr mod (by omega) h27955
  by_cases h28115 : p<452401
  · exact primeSqFrom28115 pr mod (by omega) h28115
  by_cases h28275 : p<454961
  · exact primeSqFrom28275 pr mod (by omega) h28275
  by_cases h28435 : p<457521
  · exact primeSqFrom28435 pr mod (by omega) h28435
  by_cases h28595 : p<460081
  · exact primeSqFrom28595 pr mod (by omega) h28595
  by_cases h28755 : p<462641
  · exact primeSqFrom28755 pr mod (by omega) h28755
  by_cases h28915 : p<465201
  · exact primeSqFrom28915 pr mod (by omega) h28915
  by_cases h29075 : p<467761
  · exact primeSqFrom29075 pr mod (by omega) h29075
  by_cases h29235 : p<470321
  · exact primeSqFrom29235 pr mod (by omega) h29235
  by_cases h29395 : p<472881
  · exact primeSqFrom29395 pr mod (by omega) h29395
  by_cases h29555 : p<475441
  · exact primeSqFrom29555 pr mod (by omega) h29555
  by_cases h29715 : p<478001
  · exact primeSqFrom29715 pr mod (by omega) h29715
  by_cases h29875 : p<480561
  · exact primeSqFrom29875 pr mod (by omega) h29875
  by_cases h30035 : p<483121
  · exact primeSqFrom30035 pr mod (by omega) h30035
  by_cases h30195 : p<485681
  · exact primeSqFrom30195 pr mod (by omega) h30195
  by_cases h30355 : p<488241
  · exact primeSqFrom30355 pr mod (by omega) h30355
  by_cases h30515 : p<490801
  · exact primeSqFrom30515 pr mod (by omega) h30515
  by_cases h30675 : p<493361
  · exact primeSqFrom30675 pr mod (by omega) h30675
  by_cases h30835 : p<495921
  · exact primeSqFrom30835 pr mod (by omega) h30835
  by_cases h30995 : p<498481
  · exact primeSqFrom30995 pr mod (by omega) h30995
  exact primeSqFrom31155 pr mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
