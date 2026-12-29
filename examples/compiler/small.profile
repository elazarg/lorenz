// A synthetic allocation pool for a single scheduling unit.
// These are explicit assumptions for the example, not a device database.
profile {
  groups 8;
  waves 16;
  vgpr_slots 4096;
  sgpr_slots 512;
  private_bytes 65536;
  group_bytes 65536;
  vgpr_granule 8;
  sgpr_granule 16;
  private_granule 4;
  group_granule 512;
}
