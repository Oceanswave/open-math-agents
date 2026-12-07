import OnlyPrimeRemaining
import WeightedPrimeGap898860801
import FusedBound65537
namespace PowerfulEuclid
theorem full_large_parameter : OMA.R_mo_191889_R1_H3_R1.H2:=by
  intro b k x y lower upper sq allowed start allowedK _ mods _ xp xy yp cop eq limit
  have prime:=all_remaining_prime lower upper sq allowed mods.1 start allowedK xp xy yp cop eq limit
  obtain ⟨floor,_⟩:=conic_frontier lower upper sq allowed mods.1 start allowedK xp xy yp cop eq limit
  obtain ⟨km,cap⟩:=PowerfulCofactorCharts.fusedLower65537 start allowedK cop eq limit
  obtain ⟨_,_,_,_,gap,_⟩:=gap_to_898860801 lower upper sq allowed mods.1 start allowedK xp xy yp cop eq limit
  have mem:=Nat.mem_primeFactors.mpr ⟨prime,dvd_refl b,by omega⟩
  rcases gap b mem with lo|hi <;> omega
#print axioms full_large_parameter
end PowerfulEuclid
