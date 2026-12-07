import BoxCheck410
import BoxCheck451
import BoxCheck452
import BoxCheck453
import BoxCheck454
import BoxCheck455
import BoxCheck456
import BoxCheck457
import BoxCheck458
import BoxCheck459
import BoxGlue25
import BoxGlue27
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint1792 : Cert ws 64 (⟨⟨-67108864,251658240,100663296,268435456⟩,⟨-58720256,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1805 joint1791
theorem joint1793 : Cert ws 64 (⟨⟨-58720256,251658240,100663296,268435456⟩,⟨-50331648,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1808 leaf1809
theorem joint1794 : Cert ws 64 (⟨⟨-67108864,251658240,100663296,268435456⟩,⟨-50331648,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1792 joint1793
theorem joint1795 : Cert ws 64 (⟨⟨-67108864,251658240,67108864,268435456⟩,⟨-50331648,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1790 joint1794
theorem joint1796 : Cert ws 64 (⟨⟨-67108864,234881024,67108864,268435456⟩,⟨-50331648,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1788 joint1795
theorem joint1797 : Cert ws 64 (⟨⟨-50331648,234881024,67108864,268435456⟩,⟨-33554432,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1810 leaf1811
theorem joint1798 : Cert ws 64 (⟨⟨-67108864,234881024,67108864,268435456⟩,⟨-33554432,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1796 joint1797
theorem joint1799 : Cert ws 64 (⟨⟨-67108864,234881024,0,268435456⟩,⟨-33554432,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1781 joint1798
theorem joint1800 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-33554432,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1779 joint1799
theorem joint1801 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨0,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1800 leaf1812
theorem joint1802 : Cert ws 64 (⟨⟨-58720256,260046848,134217728,268435456⟩,⟨-50331648,268435456,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1817 leaf1818
theorem joint1803 : Cert ws 64 (⟨⟨-58720256,251658240,134217728,268435456⟩,⟨-50331648,268435456,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1816 joint1802
theorem joint1804 : Cert ws 64 (⟨⟨-67108864,251658240,134217728,268435456⟩,⟨-50331648,268435456,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1815 joint1803
theorem joint1805 : Cert ws 64 (⟨⟨-67108864,251658240,134217728,268435456⟩,⟨-50331648,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1804 leaf1819
theorem joint1806 : Cert ws 64 (⟨⟨-67108864,234881024,134217728,268435456⟩,⟨-50331648,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1814 joint1805
theorem joint1807 : Cert ws 64 (⟨⟨-50331648,234881024,134217728,268435456⟩,⟨-41943040,251658240,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1820 leaf1821
theorem joint1808 : Cert ws 64 (⟨⟨-50331648,234881024,134217728,268435456⟩,⟨-33554432,251658240,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1807 leaf1822
theorem joint1809 : Cert ws 64 (⟨⟨-50331648,234881024,134217728,268435456⟩,⟨-33554432,251658240,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1808 leaf1823
theorem joint1810 : Cert ws 64 (⟨⟨-50331648,251658240,167772160,268435456⟩,⟨-41943040,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1825 leaf1826
theorem joint1811 : Cert ws 64 (⟨⟨-50331648,251658240,167772160,268435456⟩,⟨-33554432,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1810 leaf1827
theorem joint1812 : Cert ws 64 (⟨⟨-50331648,251658240,134217728,268435456⟩,⟨-33554432,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1824 joint1811
theorem joint1813 : Cert ws 64 (⟨⟨-50331648,234881024,134217728,268435456⟩,⟨-33554432,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1809 joint1812
theorem joint1814 : Cert ws 64 (⟨⟨-67108864,234881024,134217728,268435456⟩,⟨-33554432,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1806 joint1813
theorem joint1815 : Cert ws 64 (⟨⟨-67108864,234881024,134217728,268435456⟩,⟨-33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1814 leaf1828
theorem joint1816 : Cert ws 64 (⟨⟨-67108864,201326592,134217728,268435456⟩,⟨-33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1813 joint1815
theorem joint1817 : Cert ws 64 (⟨⟨-33554432,234881024,134217728,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1830 leaf1831
theorem joint1818 : Cert ws 64 (⟨⟨-33554432,201326592,134217728,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1829 joint1817
theorem joint1819 : Cert ws 64 (⟨⟨-67108864,201326592,134217728,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1816 joint1818
theorem joint1820 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1801 joint1819
theorem joint1821 : Cert ws 64 (⟨⟨-67108864,134217728,0,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1754 joint1820
theorem joint1822 : Cert ws 64 (⟨⟨-134217728,134217728,0,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1731 joint1821
theorem joint1823 : Cert ws 64 (⟨⟨-134217728,0,0,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1643 joint1822
theorem joint1824 : Cert ws 64 (⟨⟨-268435456,0,0,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1643 joint1823
theorem joint1825 : Cert ws 64 (⟨⟨-268435456,-268435456,0,268435456⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1642 joint1824
theorem joint1826 : Cert ws 64 (⟨⟨0,134217728,0,268435456⟩,⟨67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1834 leaf1835
theorem joint1827 : Cert ws 64 (⟨⟨0,134217728,0,268435456⟩,⟨134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1826 leaf1836
theorem joint1828 : Cert ws 64 (⟨⟨0,0,0,268435456⟩,⟨134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1833 joint1827
theorem joint1829 : Cert ws 64 (⟨⟨0,0,0,268435456⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1828 leaf1837
theorem joint1830 : Cert ws 64 (⟨⟨0,-268435456,0,268435456⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1832 joint1829
theorem joint1831 : Cert ws 64 (⟨⟨-268435456,-268435456,0,268435456⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1825 joint1830
end MinkowskiProjective.Bounds.Eight
