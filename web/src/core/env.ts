import type { Signature } from './signature';
import type { ModalSys } from './system';
import type { Registry } from './tree';

/** What checking needs besides the lines: the signature, the system and the node registry. */
export interface Env { sig: Signature; sys: ModalSys; reg: Registry }
