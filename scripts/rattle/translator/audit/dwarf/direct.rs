pub fn decode_into(codec: Codec, stream: &[u8], bytes: &mut [u8]) -> bool {
    codec.decode(stream, bytes)
}
