typedef struct Folder Folder;

struct Folder {
    uint32_t size;
    Folder *_Nullable parent;
};

typedef struct Disk {
    Folder *_Nullable root;
} Disk;

Folder *_Nullable folder_new(Folder *_Nullable parent)
{
    Folder *folder = (Folder *)calloc(1, sizeof(Folder));
    if (folder == nullptr) {
        return nullptr;
    }
    folder->parent = parent;
    return folder;
}

bool disk_format(Disk *_Nonnull disk)
{
    if (disk->root != nullptr) {
        return false;
    }
    disk->root = folder_new(nullptr);
    return disk->root != nullptr;
}

uint32_t folder_depth(const Folder *_Nonnull folder)
{
    uint32_t depth = 0;
    const Folder *parent = folder->parent;
    while (parent != nullptr) {
        depth ^= 1;
        parent = parent->parent;
    }
    return depth;
}

void folder_free(Folder *_Nullable folder)
{
    free(folder);
}
