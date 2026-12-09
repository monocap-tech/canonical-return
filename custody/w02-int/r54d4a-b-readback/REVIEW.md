# R5.4d.4a/b readback and range correction

BJ run 48229158129: both native jobs and publication steps PASS. Even receipt commit 5d495607d0730103e6c01e231d4718fa3e30fdf4, odd 9a1830f1eced2fcc8ff58342360c17ad0969c6e3. All 56,232 vector entries and all 27 serialized fields literally reproduced, with full NPZ SHA256 identity. No independent analytic acceptance implied.

AQ/AS full original replay run 48229711589, workflow commit 4c9cee395a6424adf1762c3cf536f8c21266cd76: in progress at readback.

Conservative range correction: the driver records 906D for deficit/surplus numerator from loose bounds |gamma|<155D, |a|<53D. For the AQ deficit the fixed term is (3*399/50+5/2)D=26.44D, so these loose bounds give <(775+106+26.44)D=907.44D<910D<2^63, not 906D. The AS numerator has fixed term 23.94D and is <905D. Use 910D for the combined static claim (or the original AQ 1000D guard). This does not modify the running original producers or their exact output acceptance, but the auxiliary range receipt must be interpreted with this correction. Remaining analytical comparators and Lean open; standing conditional index <=202.
