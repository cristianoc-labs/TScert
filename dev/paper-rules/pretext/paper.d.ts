// Temporary prototype-mode effect declarations for Pretext while Slices 1-5
// land ahead of the Pretext Probe A migration (removed when the prototype is
// deleted and Pretext verifies directly under `tools/resolvable.d.ts`).
type Footprint = {
  [location: string]:
    | "keep"
    | "init"
    | "scalar"
    | "extend"
    | "grow"
    | "any"
    | true;
};
type AtMost<P extends Footprint> = Footprint;
type Effects<P extends Footprint, T> = T;
type Join<E extends Footprint, P extends Footprint> = Footprint;
