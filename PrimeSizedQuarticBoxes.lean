import CoverBox1601
import CoverBox3889
import CoverBox4049
import CoverBox4801
import CoverBox5153
import CoverBox5233
import CoverBox5441
import CoverBox5569
import CoverBox5857
import CoverBox6337
import CoverBox6529
import CoverBox7121
import CoverBox7841
import CoverBox8209
import CoverBox8353
import CoverBox8369
import CoverBox8513
import CoverBox8609
import CoverBox8641
import CoverBox9137
import CoverBox9473
import CoverBox9521
import CoverBox9601
namespace PowerfulEuclid.CongruentFilter
theorem prime_sized_boxes : let sol:=fun p r s z:ℕ=>0<r ∧ 0<s ∧ 0<z ∧ r.Coprime s ∧
    (((r+s)%2=1 ∧ r^4+s^4=p*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=p*z^2) ∨
     (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=p*z^2+12*r^2*s^2))
  ∀p∈([1601,3889,4049,4801,5153,5233,5441,5569,5857,6337,6529,7121,7841,8209,8353,8369,8513,8609,8641,9137,9473,9521,9601]:List ℕ),∀r s z:ℕ,max r s<p → ¬sol p r s z:=by
  dsimp only
  intro p mem r s z bound sol
  obtain ⟨rp,sp,zp,_,eq⟩:=sol
  have rm:r<p:=lt_of_le_of_lt (le_max_left r s) bound
  have sm:s<p:=lt_of_le_of_lt (le_max_right r s) bound
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox1601.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox3889.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4049.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4801.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5153.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5233.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5441.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5569.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5857.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6337.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6529.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7121.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7841.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8209.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8353.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8369.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8513.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8609.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8641.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9137.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9473.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9521.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9601.excludes rp sp zp rm sm eq
#print axioms prime_sized_boxes
end PowerfulEuclid.CongruentFilter
