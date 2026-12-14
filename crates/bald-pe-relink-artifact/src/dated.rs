cache.loaded().and_then(|loaded| {
    let image = bald_output_stat::stat_output(request.output())?.identity;
    ((image.inode, image.device, image.size) == (loaded.out_ino, loaded.out_dev, loaded.out_size)
        && image.mtime_ns != loaded.out_mtime_ns)
        .then_some(image.mtime_ns)
})
