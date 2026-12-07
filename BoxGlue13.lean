import BoxCheck212
import BoxCheck213
import BoxCheck214
import BoxCheck215
import BoxCheck216
import BoxCheck217
import BoxCheck218
import BoxCheck219
import BoxCheck220
import BoxCheck221
import BoxCheck222
import BoxCheck223
import BoxCheck224
import BoxCheck225
import BoxCheck226
import BoxCheck227
import BoxGlue11
import BoxGlue12
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint832 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,117440512⟩,⟨-8388608,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b joint829 joint831
theorem joint833 : Cert ws 64 (⟨⟨-8388608,184549376,268435456,117440512⟩,⟨0,192937984,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf849 leaf850
theorem joint834 : Cert ws 64 (⟨⟨-8388608,184549376,268435456,117440512⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b joint833 leaf851
theorem joint835 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,117440512⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint832 joint834
theorem joint836 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,100663296⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint827 joint835
theorem joint837 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,100663296⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b joint823 joint836
theorem joint838 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,100663296⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint814 joint837
theorem joint839 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint800 joint838
theorem joint840 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,67108864⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b joint771 joint839
theorem joint841 : Cert ws 64 (⟨⟨-67108864,134217728,268435456,67108864⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint762 joint840
theorem joint842 : Cert ws 64 (⟨⟨-67108864,134217728,268435456,0⟩,⟨0,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint760 joint841
theorem joint843 : Cert ws 64 (⟨⟨-41943040,201326592,268435456,0⟩,⟨-33554432,209715200,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d leaf854 leaf855
theorem joint844 : Cert ws 64 (⟨⟨-37748736,209715200,268435456,16777216⟩,⟨-33554432,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf858 leaf859
theorem joint845 : Cert ws 64 (⟨⟨-41943040,209715200,268435456,16777216⟩,⟨-33554432,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf857 joint844
theorem joint846 : Cert ws 64 (⟨⟨-41943040,209715200,268435456,0⟩,⟨-33554432,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d leaf856 joint845
theorem joint847 : Cert ws 64 (⟨⟨-41943040,201326592,268435456,0⟩,⟨-33554432,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b joint843 joint846
theorem joint848 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,0⟩,⟨-33554432,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf853 joint847
theorem joint849 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,0⟩,⟨-33554432,218103808,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint848 leaf860
theorem joint850 : Cert ws 64 (⟨⟨-50331648,218103808,268435456,0⟩,⟨-33554432,234881024,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf861 leaf862
theorem joint851 : Cert ws 64 (⟨⟨-37748736,218103808,268435456,33554432⟩,⟨-33554432,226492416,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b leaf865 leaf866
theorem joint852 : Cert ws 64 (⟨⟨-41943040,218103808,268435456,33554432⟩,⟨-33554432,226492416,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a leaf864 joint851
theorem joint853 : Cert ws 64 (⟨⟨-41943040,218103808,268435456,33554432⟩,⟨-33554432,226492416,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint852 leaf867
theorem joint854 : Cert ws 64 (⟨⟨-41943040,226492416,268435456,50331648⟩,⟨-37748736,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b leaf869 leaf870
theorem joint855 : Cert ws 64 (⟨⟨-41943040,226492416,268435456,50331648⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint854 leaf871
theorem joint856 : Cert ws 64 (⟨⟨-41943040,226492416,268435456,33554432⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf868 joint855
theorem joint857 : Cert ws 64 (⟨⟨-41943040,218103808,268435456,33554432⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint853 joint856
theorem joint858 : Cert ws 64 (⟨⟨-50331648,218103808,268435456,33554432⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf863 joint857
theorem joint859 : Cert ws 64 (⟨⟨-50331648,218103808,268435456,0⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint850 joint858
theorem joint860 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,0⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint849 joint859
theorem joint861 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,0⟩,⟨-33554432,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf852 joint860
theorem joint862 : Cert ws 64 (⟨⟨-50331648,234881024,268435456,33554432⟩,⟨-41943040,251658240,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b leaf874 leaf875
theorem joint863 : Cert ws 64 (⟨⟨-50331648,234881024,268435456,33554432⟩,⟨-33554432,251658240,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint862 leaf876
theorem joint864 : Cert ws 64 (⟨⟨-50331648,234881024,268435456,0⟩,⟨-33554432,251658240,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf873 joint863
theorem joint865 : Cert ws 64 (⟨⟨-50331648,234881024,268435456,0⟩,⟨-33554432,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint864 leaf877
theorem joint866 : Cert ws 64 (⟨⟨-67108864,234881024,268435456,0⟩,⟨-33554432,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf872 joint865
theorem joint867 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,0⟩,⟨-33554432,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint861 joint866
theorem joint868 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-29360128,209715200,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf878 leaf879
theorem joint869 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-25165824,209715200,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a joint868 leaf880
theorem joint870 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,16777216⟩,⟨-29360128,209715200,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf881 leaf882
theorem joint871 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,16777216⟩,⟨-25165824,209715200,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint870 leaf883
theorem joint872 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-25165824,209715200,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint869 joint871
theorem joint873 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-25165824,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b joint872 leaf884
theorem joint874 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-16777216,218103808,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint873 leaf885
theorem joint875 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,33554432⟩,⟨-25165824,218103808,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b leaf886 leaf887
theorem joint876 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,33554432⟩,⟨-16777216,218103808,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint875 leaf888
theorem joint877 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-16777216,218103808,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint874 joint876
theorem joint878 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨-16777216,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint877 leaf889
theorem joint879 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨0,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint878 leaf890
theorem joint880 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,0⟩,⟨0,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint879 leaf891
theorem joint881 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,0⟩,⟨0,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint867 joint880
theorem joint882 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,67108864⟩,⟨-33554432,234881024,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b leaf893 leaf894
theorem joint883 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,67108864⟩,⟨-33554432,234881024,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a leaf892 joint882
theorem joint884 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,100663296⟩,⟨-33554432,218103808,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf896 leaf897
theorem joint885 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,100663296⟩,⟨-33554432,234881024,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b joint884 leaf898
theorem joint886 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,100663296⟩,⟨-33554432,234881024,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a leaf895 joint885
theorem joint887 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,67108864⟩,⟨-33554432,234881024,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint883 joint886
theorem joint888 : Cert ws 64 (⟨⟨-50331648,243269632,268435456,67108864⟩,⟨-41943040,251658240,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .a leaf901 leaf902
theorem joint889 : Cert ws 64 (⟨⟨-50331648,243269632,268435456,67108864⟩,⟨-41943040,251658240,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d joint888 leaf903
theorem joint890 : Cert ws 64 (⟨⟨-50331648,234881024,268435456,67108864⟩,⟨-41943040,251658240,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b leaf900 joint889
theorem joint891 : Cert ws 64 (⟨⟨-41943040,234881024,268435456,67108864⟩,⟨-37748736,243269632,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .b leaf904 leaf905
theorem joint892 : Cert ws 64 (⟨⟨-41943040,234881024,268435456,67108864⟩,⟨-33554432,243269632,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .a joint891 leaf906
theorem joint893 : Cert ws 64 (⟨⟨-41943040,234881024,268435456,67108864⟩,⟨-33554432,243269632,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d joint892 leaf907
theorem joint894 : Cert ws 64 (⟨⟨-41943040,234881024,268435456,67108864⟩,⟨-33554432,251658240,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b joint893 leaf908
theorem joint895 : Cert ws 64 (⟨⟨-50331648,234881024,268435456,67108864⟩,⟨-33554432,251658240,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a joint890 joint894
end MinkowskiProjective.Bounds.Eight
